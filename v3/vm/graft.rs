//! Matched benchmark. Verified claim = public key (40 bytes) || frame digest (32 bytes).
//! The signature lives in an immutable fixture. The existing 5646-byte transport
//! is an untrusted lookup index. Neither the key nor the message comes from it.
//! All signature digests, openings, paths and equality with the public root are
//! enforced in zkDSL. Hint construction runs inside aggregation for both guests.
use super::cells::{count, pack_16_bytes};
use super::error::AggregateError;
use super::hints::SubHints;
use lean_sphincs::{LeanSphincsPublicKey as Key, LeanSphincsSignature as Transport, Message};
use primitives::field::F192;
use std::sync::OnceLock;

struct Encoding {
    groups: &'static [(u32, usize)],
    limit: &'static [u8],
    columns: &'static [[u16; 16]],
}
pub(super) struct Config {
    id: usize,
    size: usize,
    a: usize,
    b: usize,
    u: usize,
    l: usize,
    r: usize,
    caps: &'static [u8],
    pos: &'static [usize],
    z: usize,
    words: &'static [u8],
    msg: Encoding,
    wots: Encoding,
}
include!("graft_config.rs");

fn profile() -> usize {
    static SELECT: OnceLock<usize> = OnceLock::new();
    *SELECT
        .get_or_init(|| std::env::var("GRAFT_ID").map_or(0, |x| x.parse().expect("profile number")))
}
pub(super) fn config() -> Option<&'static Config> {
    let id = profile();
    (id > 1).then(|| {
        CONFIGS
            .iter()
            .find(|x| x.id == id)
            .expect("unknown GP5 profile")
    })
}
pub(super) fn source() -> Option<&'static str> {
    static GUEST: OnceLock<String> = OnceLock::new();
    std::env::var_os("GRAFT_ID").map(|_| {
        GUEST
            .get_or_init(|| {
                let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
                    "../../guests/gp5_{}.py",
                    if profile() == 1 { 0 } else { profile() }
                ));
                std::fs::read_to_string(file).expect("locally pinned guest")
            })
            .as_str()
    })
}
static RAW: OnceLock<Vec<u8>> = OnceLock::new();
fn sigsize() -> usize {
    config().map_or(6772, |p| p.size)
}
pub fn fixture(path: &str, from: usize, to: usize) -> Vec<(Key, Message, Transport)> {
    let bytes = RAW.get_or_init(|| std::fs::read(path).expect("fixture"));
    let record = 80 + sigsize();
    assert_eq!(bytes.len() % record, 0);
    assert!(bytes.len() / record >= to);
    bytes
        .chunks_exact(record)
        .enumerate()
        .take(to)
        .skip(from)
        .map(|(i, chunk)| {
            let pk = Key::from_bytes(chunk[..36].try_into().unwrap());
            let msg = chunk[36..72].try_into().unwrap();
            assert_eq!(chunk[72..80], [0; 8]);
            let mut buf = [0u8; lean_sphincs::SIG_SIZE];
            buf[..8].copy_from_slice(&(i as u64).to_be_bytes());
            (pk, msg, Transport::from_bytes(&buf))
        })
        .collect()
}
pub(super) fn hints(
    pk: &Key,
    signature: &Transport,
    msg: &Message,
) -> Result<SubHints, AggregateError> {
    let idx = u64::from_be_bytes(signature.to_bytes()[..8].try_into().unwrap()) as usize;
    let len = sigsize();
    let start = idx * (80 + len) + 80;
    let sig = &RAW.get().expect("fixture")[start..start + len];
    let mut key = [0; 40];
    key[..36].copy_from_slice(&pk.to_bytes());
    key[36..].copy_from_slice(&msg[..4]);
    let m: &[u8; 32] = msg[4..].try_into().unwrap();
    match config() {
        Some(p) => gp_advice(p, &key, sig, m),
        None => sp_advice(&key, sig, m),
    }
}

fn sp_advice(key: &[u8; 40], sig: &[u8], msg: &[u8; 32]) -> Result<SubHints, AggregateError> {
    assert_eq!(sig.len(), 6772);
    let claim: Vec<_> = key
        .iter()
        .chain(msg)
        .chain(&sig[..20])
        .map(|&v| count(usize::from(v)))
        .collect();
    let mut pts = Vec::new();
    let mut markers = Vec::new();
    let mut i = 20;
    for (r, n) in [17 * 11, 45, 45, 60].into_iter().enumerate() {
        if r > 0 {
            markers.extend(sig[i..i + 4].iter().map(|&v| count(usize::from(v))));
            i += 4;
        }
        for _ in 0..n {
            pts.push(pack_16_bytes(&sig[i..i + 16]));
            pts.extend(sig[i + 16..i + 20].iter().map(|&v| count(usize::from(v))));
            i += 20;
        }
    }
    assert_eq!(i, sig.len());
    Ok(vec![
        ("ls_claim", claim),
        ("ls_points", pts),
        ("ls_counter", markers),
    ])
}

struct Big([u32; 8]);
impl Big {
    fn new(x: [u8; 32]) -> Self {
        Self(std::array::from_fn(|i| {
            u32::from_be_bytes(x[i * 4..i * 4 + 4].try_into().unwrap())
        }))
    }
    fn digit(&mut self, base: u32) -> usize {
        let mut c = 0u64;
        for w in &mut self.0 {
            let z = c << 32 | u64::from(*w);
            *w = (z / u64::from(base)) as u32;
            c = z % u64::from(base);
        }
        c as usize
    }
}
impl Encoding {
    fn advice(&self, msg: [u8; 32]) -> Option<(Vec<F192>, Vec<usize>)> {
        let mut q = Big::new(msg);
        let mut groups = Vec::new();
        let mut d = Vec::new();
        for &(base, parts) in self.groups {
            let v = q.digit(base);
            groups.push(v);
            if parts == 0 {
                d.push(v);
            } else {
                for j in 0..parts {
                    d.push((v >> (4 * j)) & 15);
                }
            }
        }
        let mut slack = Vec::new();
        let mut borrow = 0i32;
        for &top in self.limit {
            let v = q.digit(16);
            d.push(v);
            let diff = i32::from(top) - borrow - v as i32;
            borrow = i32::from(diff < 0);
            slack.push(count((diff + 16 * borrow) as usize));
            slack.push(count(borrow as usize));
        }
        if q.0 != [0; 8] || borrow != 0 {
            return None;
        }
        assert_eq!(d.len(), self.columns.len());
        let mut out: Vec<_> = d.iter().copied().map(count).collect();
        out.extend(slack);
        let mut carry = 0usize;
        for j in 0..16 {
            let total = carry
                + self
                    .columns
                    .iter()
                    .zip(&d)
                    .map(|(a, b)| usize::from(a[j]) * b)
                    .sum::<usize>();
            assert_eq!(
                total & 65535,
                usize::from(msg[31 - 2 * j]) + 256 * usize::from(msg[30 - 2 * j])
            );
            carry = total >> 16;
            out.push(count(carry));
        }
        assert_eq!(carry, 0);
        Some((out, groups))
    }
}
type Label = [u8; 21];
type Address = [u8; 32];
fn addr(
    prefix: &Address,
    role: u8,
    idx: usize,
    layer: usize,
    owner: usize,
    heap: usize,
    digit: usize,
) -> Address {
    let mut a = *prefix;
    a[21] = role;
    a[22..26].copy_from_slice(&(idx as u32).to_be_bytes());
    a[26] = layer as u8;
    a[27] = owner as u8;
    a[28..30].copy_from_slice(&(heap as u16).to_be_bytes());
    a[30] = digit as u8;
    a
}
fn label(a: &Address, children: &[Label]) -> Label {
    let mut block = [0u8; 128];
    block[..32].copy_from_slice(a);
    let end = 32 + 21 * children.len();
    block[32..end].copy_from_slice(children.as_flattened());
    let mut v: Label = keccak256::hash(&block[..end])[..21].try_into().unwrap();
    v[20] &= 0xc0;
    v
}
fn walk(mut a: Address, mut pt: Label, start: u8, cap: u8) -> Label {
    for i in start..cap {
        a[31] = i;
        pt = label(&a, &[pt]);
    }
    pt
}
fn path(a: &Address, idx: usize, child: Label, other: Label) -> Label {
    if idx & 1 == 0 {
        label(a, &[child, other])
    } else {
        label(a, &[other, child])
    }
}
fn recover(p: &Config, head: &Address, g: &[usize], pts: &[Label]) -> Label {
    let m = p.caps.len();
    let mut child = [0u8; 21];
    let index = g[0];
    for l in (0..p.r).rev() {
        let owner = if l == 0 { g[1] } else { g[2 * l] };
        let mut route = (1usize << p.l) + g[2 * l + 2];
        let rank = g[2 * l + 3];
        let word = &p.words[m * rank..m * (rank + 1)];
        let sig = &pts[l * m..(l + 1) * m];
        let a = |role, t, d| addr(head, role, index, l, owner, t, d);
        for d in (0..=p.l).rev() {
            let mut input = [[0u8; 21]; 5];
            let mut n = 0;
            for (i, depth) in p.pos.iter().copied().enumerate() {
                if d == depth {
                    let j = i + p.l;
                    input[n] = walk(a(11, route, j), sig[j], p.caps[j] - word[j], p.caps[j]);
                    n += 1;
                }
            }
            if d == p.l {
                if l + 1 != p.r {
                    input[n] = child;
                    n += 1;
                }
            } else {
                let k = g[l * 2 + 2] >> (p.l - d - 1);
                input[n + (k & 1)] = walk(a(12, 2 * route + (k & 1), 0), child, 0, p.caps[d]);
                input[n + 1 - (k & 1)] = walk(
                    a(12, 2 * route + 1 - (k & 1), 0),
                    sig[d],
                    p.caps[d] - word[d],
                    p.caps[d],
                );
                n += 2;
            }
            child = label(&a(13, route, 0), &input[..n]);
            route >>= 1;
        }
    }
    let mut off = p.r * m;
    let mut k = (1usize << p.u) + g[1];
    while k > 1 {
        child = path(&addr(head, 14, index, 0, 0, k >> 1, 0), k, child, pts[off]);
        k >>= 1;
        off += 1;
    }
    k = index;
    for level in 1..=p.b {
        child = path(&addr(head, 24, k >> 1, 1, level, 0, 0), k, child, pts[off]);
        k >>= 1;
        off += 1;
    }
    child
}
fn gp_advice(
    p: &Config,
    key: &[u8; 40],
    sig: &[u8],
    msg: &[u8; 32],
) -> Result<SubHints, AggregateError> {
    let fail = AggregateError::InvalidSignature;
    let n = p.a + p.b + p.u + p.caps.len() * p.r + p.z;
    let unused = (8 - n * 162 % 8) % 8;
    if (key[39] & 63) != 0 || (sig[sig.len() - 1] & ((1u8 << unused) - 1)) != 0 {
        return Err(fail);
    }
    let mut prefix = [0u8; 32];
    prefix[..2].copy_from_slice(&[0x85, p.id as u8]);
    prefix[2..21].copy_from_slice(&key[..19]);
    let mut st = [0u8; 121];
    st[..32].copy_from_slice(&addr(&prefix, 3, 0, 0, 0, 0, 0));
    st[32..53].copy_from_slice(&key[19..]);
    st[53..85].copy_from_slice(msg);
    st[93..].copy_from_slice(&sig[..28]);
    let d = keccak256::hash(&st);
    let (md, groups) = p.msg.advice(d).ok_or(AggregateError::InvalidSignature)?;
    let claim = key
        .iter()
        .chain(msg)
        .chain(&sig[..32])
        .map(|&b| count(usize::from(b)))
        .collect();
    let mut labels = Vec::with_capacity(n * 6);
    let mut pts = Vec::with_capacity(n);
    for i in 0..n {
        let b = i * 162;
        let pos = 32 + b / 8;
        let shift = b % 8;
        let mut x = [0u8; 21];
        for j in 0..20 {
            let z = u16::from_be_bytes([sig[pos + j], sig[pos + j + 1]]);
            x[j] = (z >> (8 - shift)) as u8;
        }
        x[20] = (sig[pos + 20] << shift) & 0xc0;
        labels.extend([
            pack_16_bytes(&x),
            count(x[16] as usize),
            count(x[17] as usize),
            count(x[18] as usize),
            count(x[19] as usize),
            count((x[20] >> 6) as usize),
        ]);
        pts.push(x);
    }
    let root = recover(p, &prefix, &groups, &pts);
    let mut data = [0u8; 57];
    data[..32].copy_from_slice(&addr(&prefix, 23, groups[0] >> p.b, 0, 0, 0, 0));
    data[32..53].copy_from_slice(&root);
    data[53..].copy_from_slice(&sig[28..32]);
    let (wd, _) = p
        .wots
        .advice(keccak256::hash(&data))
        .ok_or(AggregateError::InvalidSignature)?;
    Ok(vec![
        ("gp_claim", claim),
        ("gp_points", labels),
        ("gp_msg", md),
        ("gp_wots", wd),
    ])
}
