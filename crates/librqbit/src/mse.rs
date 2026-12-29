//! BitTorrent protocol encryption (MSE/PE, "Message Stream Encryption"), as Vuze, libtorrent and
//! others speak it: a 768-bit Diffie-Hellman exchange, then an obfuscated handshake that selects
//! RC4 (or plaintext) for the rest of the connection.
//!
//! It hides the BitTorrent protocol from traffic shaping. It is not authentication: RC4 is weak
//! and nothing is integrity-checked, so it adds no security beyond obscuring the traffic.
//!
//! Wire format (A is the side that connects, B the side that accepts; SKEY is the info hash):
//!
//! ```text
//! 1 A->B: Ya, PadA
//! 2 B->A: Yb, PadB
//! 3 A->B: HASH('req1', S), HASH('req2', SKEY) xor HASH('req3', S),
//!         ENCRYPT(VC, crypto_provide, len(PadC), PadC, len(IA)), ENCRYPT(IA)
//! 4 B->A: ENCRYPT(VC, crypto_select, len(PadD), PadD), ENCRYPT2(payload)
//! 5 A->B: ENCRYPT2(payload)
//! ```

use std::{
    io::IoSliceMut,
    pin::Pin,
    sync::LazyLock,
    task::{Context, Poll, ready},
    time::Duration,
};

use librqbit_core::hash_id::Id20;
use num_bigint::BigUint;
use rand::RngExt;
use serde::{Deserialize, Serialize};
use sha1w::{ISha1, Sha1};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt, ReadBuf};

use crate::{
    type_aliases::{BoxAsyncReadVectored, BoxAsyncWrite},
    vectored_traits::AsyncReadVectored,
};

/// When to use protocol encryption.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum EncryptionPolicy {
    /// Plaintext only: encrypted incoming connections are refused, outgoing ones are plain.
    Disabled,
    /// Accept encrypted incoming connections; connect in plaintext.
    #[default]
    Allowed,
    /// Connect encrypted, and reconnect in plaintext if the peer doesn't speak it; accept both.
    Preferred,
    /// Encrypted only, both ways.
    Required,
}

impl EncryptionPolicy {
    pub(crate) fn accepts_plaintext(self) -> bool {
        self != Self::Required
    }

    pub(crate) fn accepts_encrypted(self) -> bool {
        self != Self::Disabled
    }

    pub(crate) fn connects_encrypted(self) -> bool {
        matches!(self, Self::Preferred | Self::Required)
    }
}

#[derive(thiserror::Error, Debug)]
pub enum MseError {
    #[error("i/o error: {0}")]
    Io(#[from] std::io::Error),
    #[error("timed out")]
    Timeout,
    #[error("the peer's public key is out of range")]
    BadPublicKey,
    #[error("the peer's handshake wasn't found where it should be")]
    NoSync,
    #[error("no torrent matches the peer's encrypted info hash")]
    UnknownTorrent,
    #[error("bad verification constant")]
    BadVerificationConstant,
    #[error("padding of {0} bytes is over the limit of 512")]
    PaddingTooLong(usize),
    #[error("no crypto method in common (offered {0:#x})")]
    NoCommonMethod(u32),
    #[error("peer selected a crypto method we didn't offer ({0:#x})")]
    BadSelection(u32),
    #[error("plaintext connection, but encryption is required")]
    PlaintextRefused,
    #[error("encrypted connection, but encryption is disabled")]
    EncryptedRefused,
}

type Result<T> = std::result::Result<T, MseError>;

// The 768-bit safe prime from the MSE specification, as libtorrent uses it. Not RFC 2409's
// Oakley group 1 prime, which some implementations use by mistake and which can't interoperate.
const P_HEX: &[u8] = b"FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A63A36210000000000090563";
static P: LazyLock<BigUint> =
    LazyLock::new(|| BigUint::parse_bytes(P_HEX, 16).expect("valid prime"));
const G: u32 = 2;
const KEY_LEN: usize = 96;
const VC: [u8; 8] = [0; 8];
const MAX_PAD: usize = 512;
const CRYPTO_PLAINTEXT: u32 = 0x01;
const CRYPTO_RC4: u32 = 0x02;
// A request from one write over the threshold is split so the encrypted copy stays small.
const MAX_WRITE_CHUNK: usize = 64 * 1024;

fn sha1(parts: &[&[u8]]) -> [u8; 20] {
    let mut h = Sha1::new();
    for p in parts {
        h.update(p);
    }
    h.finish()
}

/// HASH('req2', SKEY): what an accepting side compares against to find the torrent.
pub(crate) fn req2_hash(info_hash: &Id20) -> [u8; 20] {
    sha1(&[b"req2", &info_hash.0])
}

/// RC4 with the first 1024 bytes of keystream dropped, as MSE requires.
#[derive(Clone)]
struct Rc4 {
    s: [u8; 256],
    i: u8,
    j: u8,
}

impl Rc4 {
    fn new(key: &[u8]) -> Self {
        let mut s = [0u8; 256];
        for (v, i) in s.iter_mut().zip(0..=u8::MAX) {
            *v = i;
        }
        let mut j = 0u8;
        for i in 0..256 {
            j = j.wrapping_add(s[i]).wrapping_add(key[i % key.len()]);
            s.swap(i, j as usize);
        }
        let mut rc4 = Self { s, i: 0, j: 0 };
        rc4.apply(&mut [0u8; 1024]);
        rc4
    }

    fn apply(&mut self, data: &mut [u8]) {
        for b in data {
            self.i = self.i.wrapping_add(1);
            self.j = self.j.wrapping_add(self.s[self.i as usize]);
            self.s.swap(self.i as usize, self.j as usize);
            let k = self.s[self.s[self.i as usize].wrapping_add(self.s[self.j as usize]) as usize];
            *b ^= k;
        }
    }
}

struct KeyPair {
    private: BigUint,
    public: [u8; KEY_LEN],
}

fn to_key_bytes(n: &BigUint) -> [u8; KEY_LEN] {
    let b = n.to_bytes_be();
    let mut out = [0u8; KEY_LEN];
    out[KEY_LEN - b.len()..].copy_from_slice(&b);
    out
}

impl KeyPair {
    fn generate() -> Self {
        // 160 random bits, as the spec recommends (at least 128).
        let mut x = [0u8; 20];
        rand::rng().fill(&mut x[..]);
        let private = BigUint::from_bytes_be(&x);
        let public = to_key_bytes(&BigUint::from(G).modpow(&private, &P));
        Self { private, public }
    }

    fn shared_secret(&self, peer_public: &[u8]) -> Result<[u8; KEY_LEN]> {
        let y = BigUint::from_bytes_be(peer_public);
        let one = BigUint::from(1u32);
        // 1 and P-1 (and anything out of range) would make the secret guessable.
        if y <= one || y >= &*P - &one {
            return Err(MseError::BadPublicKey);
        }
        Ok(to_key_bytes(&y.modpow(&self.private, &P)))
    }
}

/// The two ciphers: the connecting side (A) encrypts with keyA, the accepting side with keyB.
fn ciphers(secret: &[u8], info_hash: &Id20, connecting: bool) -> (Rc4, Rc4) {
    let key_a = Rc4::new(&sha1(&[b"keyA", secret, &info_hash.0]));
    let key_b = Rc4::new(&sha1(&[b"keyB", secret, &info_hash.0]));
    if connecting {
        (key_a, key_b)
    } else {
        (key_b, key_a)
    }
}

fn random_pad() -> Vec<u8> {
    let mut rng = rand::rng();
    let mut pad = vec![0u8; rng.random_range(0..=MAX_PAD)];
    rng.fill(&mut pad[..]);
    pad
}

/// Reads the handshake in pieces, keeping whatever came in past it for the stream that follows.
struct HandshakeReader {
    inner: BoxAsyncReadVectored,
    buf: Vec<u8>,
}

impl HandshakeReader {
    async fn fill(&mut self, n: usize) -> Result<()> {
        while self.buf.len() < n {
            let mut chunk = [0u8; 1024];
            let got = self.inner.read(&mut chunk).await?;
            if got == 0 {
                return Err(std::io::Error::from(std::io::ErrorKind::UnexpectedEof).into());
            }
            self.buf.extend_from_slice(&chunk[..got]);
        }
        Ok(())
    }

    async fn take(&mut self, n: usize) -> Result<Vec<u8>> {
        self.fill(n).await?;
        Ok(self.buf.drain(..n).collect())
    }

    /// Skips to just past `needle`, which must start within `max_skip` bytes.
    async fn skip_past(&mut self, needle: &[u8], max_skip: usize) -> Result<()> {
        loop {
            if let Some(pos) = self.buf.windows(needle.len()).position(|w| w == needle) {
                if pos > max_skip {
                    return Err(MseError::NoSync);
                }
                self.buf.drain(..pos + needle.len());
                return Ok(());
            }
            if self.buf.len() >= max_skip + needle.len() {
                return Err(MseError::NoSync);
            }
            let want = self.buf.len() + 1;
            self.fill(want).await?;
        }
    }

    fn into_parts(self) -> (Vec<u8>, BoxAsyncReadVectored) {
        (self.buf, self.inner)
    }
}

async fn with_timeout<T>(timeout: Duration, f: impl Future<Output = Result<T>>) -> Result<T> {
    tokio::time::timeout(timeout, f)
        .await
        .map_err(|_| MseError::Timeout)?
}

/// An encrypted connection, and what already came in past the handshake (decrypted), which the
/// BitTorrent handshake reader must start from.
pub(crate) struct Encrypted {
    pub read: BoxAsyncReadVectored,
    pub write: BoxAsyncWrite,
    pub already_read: Vec<u8>,
}

/// Encrypts a connection we opened to a peer for `info_hash`. Offers RC4 only.
pub(crate) async fn initiate(
    read: BoxAsyncReadVectored,
    mut write: BoxAsyncWrite,
    info_hash: &Id20,
    timeout: Duration,
) -> Result<Encrypted> {
    with_timeout(timeout, async move {
        let keys = KeyPair::generate();
        write
            .write_all(&[&keys.public[..], &random_pad()].concat())
            .await?;

        let mut hs = HandshakeReader {
            inner: read,
            buf: Vec::new(),
        };
        let yb = hs.take(KEY_LEN).await?;
        let secret = keys.shared_secret(&yb)?;
        let (mut encrypt, mut decrypt) = ciphers(&secret, info_hash, true);

        let req3 = sha1(&[b"req3", &secret]);
        let mut obfuscated = req2_hash(info_hash);
        obfuscated.iter_mut().zip(req3).for_each(|(a, b)| *a ^= b);
        let mut tail = Vec::with_capacity(8 + 4 + 2 + 2);
        tail.extend_from_slice(&VC);
        tail.extend_from_slice(&CRYPTO_RC4.to_be_bytes());
        tail.extend_from_slice(&0u16.to_be_bytes()); // len(PadC)
        tail.extend_from_slice(&0u16.to_be_bytes()); // len(IA): the BitTorrent handshake follows on its own
        encrypt.apply(&mut tail);
        write
            .write_all(&[&sha1(&[b"req1", &secret])[..], &obfuscated, &tail].concat())
            .await?;
        write.flush().await?;

        // B's reply starts with ENCRYPT(VC), after up to 512 bytes of PadB.
        let mut encrypted_vc = VC;
        decrypt.clone().apply(&mut encrypted_vc);
        hs.skip_past(&encrypted_vc, MAX_PAD).await?;
        decrypt.apply(&mut [0u8; 8]); // VC, already matched

        let mut head = hs.take(6).await?;
        decrypt.apply(&mut head);
        let select = u32::from_be_bytes(head[..4].try_into().unwrap());
        let pad_len = u16::from_be_bytes(head[4..6].try_into().unwrap()) as usize;
        if pad_len > MAX_PAD {
            return Err(MseError::PaddingTooLong(pad_len));
        }
        let mut pad = hs.take(pad_len).await?;
        decrypt.apply(&mut pad);
        if select != CRYPTO_RC4 {
            return Err(MseError::BadSelection(select));
        }

        let (mut already_read, inner) = hs.into_parts();
        decrypt.apply(&mut already_read);
        Ok(Encrypted {
            read: Box::new(Rc4Read::new(inner, decrypt)),
            write: Box::new(Rc4Write::new(write, encrypt)),
            already_read,
        })
    })
    .await
}

/// What `respond` found on an incoming connection.
pub(crate) struct Accepted {
    /// The torrent the peer asked for.
    pub info_hash: Option<Id20>,
    pub encrypted: bool,
    pub read: BoxAsyncReadVectored,
    pub write: BoxAsyncWrite,
    /// Bytes already read off the connection, decrypted: the BitTorrent handshake reader starts
    /// from these.
    pub already_read: Vec<u8>,
}

/// Answers an incoming connection that didn't start with a plaintext BitTorrent handshake as MSE.
/// `first_bytes` are what was already read off it. `torrent_for` maps HASH('req2', info hash)
/// back to the info hash of one of our torrents.
pub(crate) async fn respond(
    first_bytes: Vec<u8>,
    read: BoxAsyncReadVectored,
    mut write: BoxAsyncWrite,
    policy: EncryptionPolicy,
    torrent_for: impl Fn(&[u8; 20]) -> Option<Id20>,
    timeout: Duration,
) -> Result<Accepted> {
    with_timeout(timeout, async move {
        let mut hs = HandshakeReader {
            inner: read,
            buf: first_bytes,
        };
        if !policy.accepts_encrypted() {
            return Err(MseError::EncryptedRefused);
        }

        let ya = hs.take(KEY_LEN).await?;
        let keys = KeyPair::generate();
        let secret = keys.shared_secret(&ya)?;
        write
            .write_all(&[&keys.public[..], &random_pad()].concat())
            .await?;
        write.flush().await?;

        // A's HASH('req1', S) comes after up to 512 bytes of PadA.
        hs.skip_past(&sha1(&[b"req1", &secret]), MAX_PAD).await?;
        let mut obfuscated: [u8; 20] = hs.take(20).await?.try_into().unwrap();
        let req3 = sha1(&[b"req3", &secret]);
        obfuscated.iter_mut().zip(req3).for_each(|(a, b)| *a ^= b);
        let info_hash = torrent_for(&obfuscated).ok_or(MseError::UnknownTorrent)?;
        let (mut encrypt, mut decrypt) = ciphers(&secret, &info_hash, false);

        let mut head = hs.take(8 + 4 + 2).await?;
        decrypt.apply(&mut head);
        if head[..8] != VC {
            return Err(MseError::BadVerificationConstant);
        }
        let provide = u32::from_be_bytes(head[8..12].try_into().unwrap());
        let pad_len = u16::from_be_bytes(head[12..14].try_into().unwrap()) as usize;
        if pad_len > MAX_PAD {
            return Err(MseError::PaddingTooLong(pad_len));
        }
        let mut pad = hs.take(pad_len).await?;
        decrypt.apply(&mut pad);
        let mut ia_len = hs.take(2).await?;
        decrypt.apply(&mut ia_len);
        let ia_len = u16::from_be_bytes(ia_len[..].try_into().unwrap()) as usize;
        // The initial payload (usually A's BitTorrent handshake) is always encrypted.
        let mut ia = hs.take(ia_len).await?;
        decrypt.apply(&mut ia);

        let select = if provide & CRYPTO_RC4 != 0 {
            CRYPTO_RC4
        } else if provide & CRYPTO_PLAINTEXT != 0 && policy.accepts_plaintext() {
            CRYPTO_PLAINTEXT
        } else {
            return Err(MseError::NoCommonMethod(provide));
        };
        let mut reply = Vec::with_capacity(8 + 4 + 2);
        reply.extend_from_slice(&VC);
        reply.extend_from_slice(&select.to_be_bytes());
        reply.extend_from_slice(&0u16.to_be_bytes()); // len(PadD)
        encrypt.apply(&mut reply);
        write.write_all(&reply).await?;
        write.flush().await?;

        // The initial payload comes first, then whatever arrived after it (still encrypted under RC4).
        let (mut leftover, inner) = hs.into_parts();
        let (read, write): (BoxAsyncReadVectored, BoxAsyncWrite) = if select == CRYPTO_RC4 {
            decrypt.apply(&mut leftover);
            (
                Box::new(Rc4Read::new(inner, decrypt)),
                Box::new(Rc4Write::new(write, encrypt)),
            )
        } else {
            (inner, write)
        };
        ia.extend_from_slice(&leftover);
        Ok(Accepted {
            info_hash: Some(info_hash),
            encrypted: select == CRYPTO_RC4,
            read,
            write,
            already_read: ia,
        })
    })
    .await
}

/// Decrypts what `inner` reads.
struct Rc4Read<R> {
    inner: R,
    rc4: Rc4,
    scratch: Vec<u8>,
}

impl<R> Rc4Read<R> {
    fn new(inner: R, rc4: Rc4) -> Self {
        Self {
            inner,
            rc4,
            scratch: Vec::new(),
        }
    }
}

impl<R: AsyncRead + Unpin> AsyncRead for Rc4Read<R> {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<std::io::Result<()>> {
        let this = self.get_mut();
        let before = buf.filled().len();
        ready!(Pin::new(&mut this.inner).poll_read(cx, buf))?;
        this.rc4.apply(&mut buf.filled_mut()[before..]);
        Poll::Ready(Ok(()))
    }
}

impl<R: AsyncReadVectored + Unpin> AsyncReadVectored for Rc4Read<R> {
    fn poll_read_vectored(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        vec: &mut [IoSliceMut<'_>],
    ) -> Poll<std::io::Result<usize>> {
        // Not the inner vectored read: an inner reader may advance the slices as it fills them
        // (librqbit-utp does), so afterwards they no longer point at what it wrote. Read into our
        // own buffer, decrypt it, and copy it out in order.
        let this = self.get_mut();
        let want = vec
            .iter()
            .map(|s| s.len())
            .sum::<usize>()
            .min(MAX_WRITE_CHUNK);
        if want == 0 {
            return Poll::Ready(Ok(0));
        }
        this.scratch.resize(want, 0);
        let mut rb = ReadBuf::new(&mut this.scratch[..want]);
        ready!(Pin::new(&mut this.inner).poll_read(cx, &mut rb))?;
        let n = rb.filled().len();
        this.rc4.apply(&mut this.scratch[..n]);
        let mut done = 0;
        for slice in vec.iter_mut() {
            if done == n {
                break;
            }
            let k = (n - done).min(slice.len());
            slice[..k].copy_from_slice(&this.scratch[done..done + k]);
            done += k;
        }
        Poll::Ready(Ok(n))
    }
}

/// Encrypts what is written to `inner`, holding nothing back: bytes reported written have reached
/// `inner`, as with an unencrypted stream. (librqbit doesn't flush after each message, so bytes
/// held back here would sit until the next write: at the end of a transfer, forever.)
struct Rc4Write<W> {
    inner: W,
    rc4: Rc4,
    scratch: Vec<u8>,
}

impl<W> Rc4Write<W> {
    fn new(inner: W, rc4: Rc4) -> Self {
        Self {
            inner,
            rc4,
            scratch: Vec::new(),
        }
    }
}

impl<W: AsyncWrite + Unpin> AsyncWrite for Rc4Write<W> {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<std::io::Result<usize>> {
        let this = self.get_mut();
        let n = buf.len().min(MAX_WRITE_CHUNK);
        this.scratch.clear();
        this.scratch.extend_from_slice(&buf[..n]);
        // Encrypt with a copy of the cipher: RC4 can't be rewound, and `inner` may take only part
        // of this, or none of it (Pending), in which case the caller offers the rest again.
        let mut after = this.rc4.clone();
        after.apply(&mut this.scratch);
        let taken = ready!(Pin::new(&mut this.inner).poll_write(cx, &this.scratch))?;
        if taken == n {
            this.rc4 = after;
        } else {
            this.scratch.truncate(taken);
            this.rc4.apply(&mut this.scratch); // advance by exactly what went out
        }
        Poll::Ready(Ok(taken))
    }

    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        Pin::new(&mut self.get_mut().inner).poll_flush(cx)
    }

    fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        Pin::new(&mut self.get_mut().inner).poll_shutdown(cx)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vectored_traits::AsyncReadVectoredExt;

    fn duplex_pair() -> (
        (BoxAsyncReadVectored, BoxAsyncWrite),
        (BoxAsyncReadVectored, BoxAsyncWrite),
    ) {
        let (a, b) = tokio::io::duplex(64 * 1024);
        let (ar, aw) = tokio::io::split(a);
        let (br, bw) = tokio::io::split(b);
        use crate::vectored_traits::AsyncReadVectoredIntoCompat;
        (
            (Box::new(ar.into_vectored_compat()), Box::new(aw)),
            (Box::new(br.into_vectored_compat()), Box::new(bw)),
        )
    }

    #[test]
    fn prime_is_the_one_libtorrent_uses() {
        assert_eq!(P.bits(), 768);
        assert!(P_HEX.ends_with(b"A63A36210000000000090563"));
    }

    #[test]
    fn rc4_matches_known_vector() {
        // RC4("Key") over "Plaintext" is BBF316E8D940AF0AD3 before any discard; with the 1024-byte
        // discard the stream continues, so check the raw cipher by rebuilding it without one.
        let mut rc4 = Rc4 {
            s: [0; 256],
            i: 0,
            j: 0,
        };
        for (v, i) in rc4.s.iter_mut().zip(0..=u8::MAX) {
            *v = i;
        }
        let key = b"Key";
        let mut j = 0u8;
        for i in 0..256 {
            j = j.wrapping_add(rc4.s[i]).wrapping_add(key[i % key.len()]);
            rc4.s.swap(i, j as usize);
        }
        let mut data = *b"Plaintext";
        rc4.apply(&mut data);
        assert_eq!(data, [0xBB, 0xF3, 0x16, 0xE8, 0xD9, 0x40, 0xAF, 0x0A, 0xD3]);
    }

    #[test]
    fn both_sides_derive_the_same_secret() {
        let (a, b) = (KeyPair::generate(), KeyPair::generate());
        assert_eq!(
            a.shared_secret(&b.public).unwrap(),
            b.shared_secret(&a.public).unwrap()
        );
    }

    #[test]
    fn weak_public_keys_are_refused() {
        let a = KeyPair::generate();
        let mut one = [0u8; KEY_LEN];
        one[KEY_LEN - 1] = 1;
        assert!(matches!(a.shared_secret(&one), Err(MseError::BadPublicKey)));
        let p_minus_one = to_key_bytes(&(&*P - BigUint::from(1u32)));
        assert!(matches!(
            a.shared_secret(&p_minus_one),
            Err(MseError::BadPublicKey)
        ));
    }

    #[tokio::test]
    async fn initiate_and_respond_talk_to_each_other() {
        let info_hash = Id20::new([7; 20]);
        let ((ar, aw), (br, bw)) = duplex_pair();
        let responder = tokio::spawn(async move {
            respond(
                Vec::new(),
                br,
                bw,
                EncryptionPolicy::Required,
                |obf| (*obf == req2_hash(&info_hash)).then_some(info_hash),
                Duration::from_secs(5),
            )
            .await
        });
        let Encrypted {
            read: mut ar,
            write: mut aw,
            already_read,
        } = initiate(ar, aw, &info_hash, Duration::from_secs(5))
            .await
            .unwrap();
        assert!(
            already_read.is_empty(),
            "nothing was sent past the handshake"
        );
        let mut accepted = responder.await.unwrap().unwrap();
        assert_eq!(accepted.info_hash, Some(info_hash));
        assert!(accepted.encrypted);

        // Both directions, larger than one write chunk, read back vectored.
        let big: Vec<u8> = (0..200_000u32)
            .map(|i| u8::try_from(i % 251).unwrap())
            .collect();
        let reader = tokio::spawn(async move {
            let mut got = vec![0u8; 200_000];
            // Whatever the handshake read past itself comes first.
            let mut filled = accepted.already_read.len();
            got[..filled].copy_from_slice(&accepted.already_read);
            while filled < got.len() {
                let mut slices = [IoSliceMut::new(&mut got[filled..])];
                filled += accepted.read.read_vectored(&mut slices).await.unwrap();
            }
            accepted.write.write_all(b"pong").await.unwrap();
            accepted.write.flush().await.unwrap();
            got
        });
        aw.write_all(&big).await.unwrap();
        aw.flush().await.unwrap();
        assert_eq!(reader.await.unwrap(), big);
        let mut pong = [0u8; 4];
        ar.read_exact(&mut pong).await.unwrap();
        assert_eq!(&pong, b"pong");
    }

    /// Fills slices like librqbit-utp: `IoSliceMut::advance` as it goes, so afterwards the
    /// caller's slices point past what was written.
    struct AdvancingReader(Vec<u8>, usize);

    impl AsyncRead for AdvancingReader {
        fn poll_read(
            self: Pin<&mut Self>,
            _cx: &mut Context<'_>,
            buf: &mut ReadBuf<'_>,
        ) -> Poll<std::io::Result<()>> {
            let this = self.get_mut();
            let n = (this.0.len() - this.1).min(buf.remaining()).min(7);
            buf.put_slice(&this.0[this.1..this.1 + n]);
            this.1 += n;
            Poll::Ready(Ok(()))
        }
    }

    impl AsyncReadVectored for AdvancingReader {
        fn poll_read_vectored(
            self: Pin<&mut Self>,
            _cx: &mut Context<'_>,
            mut bufs: &mut [IoSliceMut<'_>],
        ) -> Poll<std::io::Result<usize>> {
            let this = self.get_mut();
            let mut written = 0;
            while let Some(b) = bufs.first_mut() {
                if b.is_empty() {
                    bufs = &mut bufs[1..];
                    continue;
                }
                let n = (this.0.len() - this.1).min(b.len()).min(7);
                if n == 0 {
                    break;
                }
                b[..n].copy_from_slice(&this.0[this.1..this.1 + n]);
                b.advance(n);
                this.1 += n;
                written += n;
            }
            Poll::Ready(Ok(written))
        }
    }

    #[tokio::test]
    async fn decrypts_correctly_over_a_reader_that_advances_slices() {
        let plain: Vec<u8> = (0..300u32)
            .map(|i| u8::try_from(i * 7 % 256).unwrap())
            .collect();
        let mut wire = plain.clone();
        Rc4::new(b"key").apply(&mut wire);
        let mut r = Rc4Read::new(AdvancingReader(wire, 0), Rc4::new(b"key"));
        let mut got = vec![0u8; plain.len()];
        let mut filled = 0;
        while filled < got.len() {
            let half = (got.len() - filled) / 2;
            let (a, b) = got[filled..].split_at_mut(half);
            let mut slices = [IoSliceMut::new(a), IoSliceMut::new(b)];
            filled += r.read_vectored(&mut slices).await.unwrap();
        }
        assert_eq!(got, plain);
    }

    /// Takes at most 5 bytes a call and says Pending (waking itself) every other call, like a
    /// stream that's often busy (librqbit-utp yields every 8 KiB).
    struct BusyWriter {
        got: Vec<u8>,
        calls: usize,
    }

    impl AsyncWrite for BusyWriter {
        fn poll_write(
            self: Pin<&mut Self>,
            cx: &mut Context<'_>,
            buf: &[u8],
        ) -> Poll<std::io::Result<usize>> {
            let this = self.get_mut();
            this.calls += 1;
            if this.calls % 2 == 0 {
                cx.waker().wake_by_ref();
                return Poll::Pending;
            }
            let n = buf.len().min(5);
            this.got.extend_from_slice(&buf[..n]);
            Poll::Ready(Ok(n))
        }

        fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
            Poll::Ready(Ok(()))
        }

        fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
            Poll::Ready(Ok(()))
        }
    }

    #[tokio::test]
    async fn everything_written_reaches_a_busy_stream_without_a_flush() {
        let plain: Vec<u8> = (0..100u8).collect();
        let mut w = Rc4Write::new(
            BusyWriter {
                got: Vec::new(),
                calls: 0,
            },
            Rc4::new(b"key"),
        );
        // No flush: librqbit doesn't flush after each message, so a written byte must be out.
        w.write_all(&plain).await.unwrap();
        let mut got = w.inner.got.clone();
        Rc4::new(b"key").apply(&mut got);
        assert_eq!(got, plain);
    }

    #[tokio::test]
    async fn unknown_torrent_is_refused() {
        let ((ar, aw), (br, bw)) = duplex_pair();
        let responder = tokio::spawn(async move {
            respond(
                Vec::new(),
                br,
                bw,
                EncryptionPolicy::Allowed,
                |_| None,
                Duration::from_secs(5),
            )
            .await
        });
        let _ = initiate(ar, aw, &Id20::new([1; 20]), Duration::from_secs(2)).await;
        assert!(matches!(
            responder.await.unwrap(),
            Err(MseError::UnknownTorrent)
        ));
    }

    #[tokio::test]
    async fn encrypted_peer_is_refused_when_encryption_is_disabled() {
        let ((ar, aw), (br, bw)) = duplex_pair();
        let responder = tokio::spawn(async move {
            respond(
                Vec::new(),
                br,
                bw,
                EncryptionPolicy::Disabled,
                |_| None,
                Duration::from_secs(5),
            )
            .await
        });
        let _ = initiate(ar, aw, &Id20::new([1; 20]), Duration::from_secs(2)).await;
        assert!(matches!(
            responder.await.unwrap(),
            Err(MseError::EncryptedRefused)
        ));
    }
}
