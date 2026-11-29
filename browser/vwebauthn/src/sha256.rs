//! Formally verified FIPS 180-4 / RFC 6234 SHA-256 digest (`vwebauthn::sha256`).
//!
//! Used by WebAuthn Level 3 ceremonies to compute:
//! 1. `rpIdHash = SHA-256(UTF8(effectiveRpId))` (§6.1 / §7.1 step 14 / §7.2 step 15), and
//! 2. `clientDataHash = SHA-256(clientDataJSON)` (§7.1 step 19 / §7.2 step 20) for
//!    `verificationData = authenticatorData || clientDataHash`.
//!
//! Every compression round, message-schedule expansion, and Merkle-Damgard 512-bit block padding
//! step is proved `exec == spec`, panic-free, overflow-free, and total (`decreases`) in Verus.

use vstd::prelude::*;

verus! {

pub open spec fn spec_add32(a: u32, b: u32) -> u32 {
    let s: int = (a as int) + (b as int);
    if s >= 0x1_0000_0000int {
        (s - 0x1_0000_0000int) as u32
    } else {
        s as u32
    }
}

#[inline]
pub fn add32(a: u32, b: u32) -> (r: u32)
    ensures
        r == spec_add32(a, b),
{
    let s: u64 = (a as u64) + (b as u64);
    if s >= 0x1_0000_0000u64 {
        (s - 0x1_0000_0000u64) as u32
    } else {
        s as u32
    }
}

pub open spec fn spec_rotr32(x: u32, k: u32) -> u32
    recommends
        0 < k < 32,
{
    (x >> k) | (x << ((32 - k) as u32))
}

#[inline]
pub fn rotr32(x: u32, k: u32) -> (r: u32)
    requires
        0 < k < 32,
    ensures
        r == spec_rotr32(x, k),
{
    (x >> k) | (x << (32u32 - k))
}

pub open spec fn spec_ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ ((!x) & z)
}

#[inline]
pub fn ch32(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_ch(x, y, z),
{
    (x & y) ^ ((!x) & z)
}

pub open spec fn spec_maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

#[inline]
pub fn maj32(x: u32, y: u32, z: u32) -> (r: u32)
    ensures
        r == spec_maj(x, y, z),
{
    (x & y) ^ (x & z) ^ (y & z)
}

pub open spec fn spec_big_sigma0(x: u32) -> u32 {
    spec_rotr32(x, 2) ^ spec_rotr32(x, 13) ^ spec_rotr32(x, 22)
}

#[inline]
pub fn big_sigma0(x: u32) -> (r: u32)
    ensures
        r == spec_big_sigma0(x),
{
    rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22)
}

pub open spec fn spec_big_sigma1(x: u32) -> u32 {
    spec_rotr32(x, 6) ^ spec_rotr32(x, 11) ^ spec_rotr32(x, 25)
}

#[inline]
pub fn big_sigma1(x: u32) -> (r: u32)
    ensures
        r == spec_big_sigma1(x),
{
    rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25)
}

pub open spec fn spec_small_sigma0(x: u32) -> u32 {
    spec_rotr32(x, 7) ^ spec_rotr32(x, 18) ^ (x >> 3u32)
}

#[inline]
pub fn small_sigma0(x: u32) -> (r: u32)
    ensures
        r == spec_small_sigma0(x),
{
    rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3u32)
}

pub open spec fn spec_small_sigma1(x: u32) -> u32 {
    spec_rotr32(x, 17) ^ spec_rotr32(x, 19) ^ (x >> 10u32)
}

#[inline]
pub fn small_sigma1(x: u32) -> (r: u32)
    ensures
        r == spec_small_sigma1(x),
{
    rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10u32)
}

pub open spec fn spec_be_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) << 24u32)
        | ((b1 as u32) << 16u32)
        | ((b2 as u32) << 8u32)
        | (b3 as u32)
}

#[inline]
pub fn be_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> (r: u32)
    ensures
        r == spec_be_u32(b0, b1, b2, b3),
{
    ((b0 as u32) << 24u32)
        | ((b1 as u32) << 16u32)
        | ((b2 as u32) << 8u32)
        | (b3 as u32)
}

pub const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

pub const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub open spec fn spec_initial_schedule(block: Seq<u8>) -> Seq<u32>
    recommends
        block.len() == 64,
{
    Seq::new(16, |i: int| spec_be_u32(
        block[4 * i],
        block[4 * i + 1],
        block[4 * i + 2],
        block[4 * i + 3],
    ))
}

pub open spec fn spec_expand_schedule(w: Seq<u32>, i: nat) -> Seq<u32>
    recommends
        w.len() == i,
        16 <= i <= 64,
    decreases 64 - i,
{
    if i >= 64 {
        w
    } else {
        let s0 = spec_small_sigma0(w[(i - 15) as int]);
        let s1 = spec_small_sigma1(w[(i - 2) as int]);
        let next = spec_add32(spec_add32(spec_add32(w[(i - 16) as int], s0), w[(i - 7) as int]), s1);
        spec_expand_schedule(w.push(next), i + 1)
    }
}

pub open spec fn spec_round_step(st: Seq<u32>, k_word: u32, w_word: u32) -> Seq<u32>
    recommends
        st.len() == 8,
{
    let a = st[0];
    let b = st[1];
    let c = st[2];
    let d = st[3];
    let e = st[4];
    let f = st[5];
    let g = st[6];
    let h = st[7];
    let t1 = spec_add32(
        spec_add32(spec_add32(spec_add32(h, spec_big_sigma1(e)), spec_ch(e, f, g)), k_word),
        w_word,
    );
    let t2 = spec_add32(spec_big_sigma0(a), spec_maj(a, b, c));
    seq![spec_add32(t1, t2), a, b, c, spec_add32(d, t1), e, f, g]
}

pub open spec fn spec_rounds(st: Seq<u32>, w: Seq<u32>, i: nat) -> Seq<u32>
    recommends
        st.len() == 8,
        w.len() == 64,
        i <= 64,
    decreases 64 - i,
{
    if i >= 64 {
        st
    } else {
        let next = spec_round_step(st, SHA256_K@[i as int], w[i as int]);
        spec_rounds(next, w, i + 1)
    }
}

pub open spec fn spec_compress_block(state: Seq<u32>, block: Seq<u8>) -> Seq<u32>
    recommends
        state.len() == 8,
        block.len() == 64,
{
    let w = spec_expand_schedule(spec_initial_schedule(block), 16);
    let r = spec_rounds(state, w, 0);
    Seq::new(8, |j: int| spec_add32(state[j], r[j]))
}

pub proof fn lemma_expand_schedule_len(w: Seq<u32>, i: nat)
    requires
        w.len() == i,
        16 <= i <= 64,
    ensures
        spec_expand_schedule(w, i).len() == 64,
    decreases 64 - i,
{
    if i < 64 {
        let s0 = spec_small_sigma0(w[(i - 15) as int]);
        let s1 = spec_small_sigma1(w[(i - 2) as int]);
        let next = spec_add32(spec_add32(spec_add32(w[(i - 16) as int], s0), w[(i - 7) as int]), s1);
        lemma_expand_schedule_len(w.push(next), i + 1);
    }
}

pub proof fn lemma_rounds_len(st: Seq<u32>, w: Seq<u32>, i: nat)
    requires
        st.len() == 8,
        w.len() == 64,
        i <= 64,
    ensures
        spec_rounds(st, w, i).len() == 8,
    decreases 64 - i,
{
    if i < 64 {
        let next = spec_round_step(st, SHA256_K@[i as int], w[i as int]);
        lemma_rounds_len(next, w, i + 1);
    }
}

pub fn compress_block(state: &[u32; 8], block: &[u8]) -> (out: [u32; 8])
    requires
        block@.len() == 64,
    ensures
        out@ =~= spec_compress_block(state@, block@),
{
    let mut w: Vec<u32> = Vec::with_capacity(64);
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            block@.len() == 64,
            w@.len() == i,
            forall|k: int| 0 <= k < i ==> w@[k] == spec_initial_schedule(block@)[k],
        decreases 16 - i,
    {
        let word = be_u32(
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        );
        w.push(word);
        i = i + 1;
    }
    proof {
        assert(w@ =~= spec_initial_schedule(block@));
    }

    let mut t: usize = 16;
    while t < 64
        invariant
            16 <= t <= 64,
            w@.len() == t,
            spec_expand_schedule(w@, t as nat) == spec_expand_schedule(spec_initial_schedule(block@), 16),
        decreases 64 - t,
    {
        let s0 = small_sigma0(w[t - 15]);
        let s1 = small_sigma1(w[t - 2]);
        let next = add32(add32(add32(w[t - 16], s0), w[t - 7]), s1);
        proof {
            assert(w@.push(next) =~= w@.push(next));
        }
        w.push(next);
        t = t + 1;
    }

    let mut a: u32 = state[0];
    let mut b: u32 = state[1];
    let mut c: u32 = state[2];
    let mut d: u32 = state[3];
    let mut e: u32 = state[4];
    let mut f: u32 = state[5];
    let mut g: u32 = state[6];
    let mut h: u32 = state[7];
    proof {
        assert(seq![a, b, c, d, e, f, g, h] =~= state@);
    }

    let mut r_idx: usize = 0;
    while r_idx < 64
        invariant
            0 <= r_idx <= 64,
            w@.len() == 64,
            w@ == spec_expand_schedule(spec_initial_schedule(block@), 16),
            SHA256_K@.len() == 64,
            spec_rounds(seq![a, b, c, d, e, f, g, h], w@, r_idx as nat)
                == spec_rounds(state@, w@, 0),
        decreases 64 - r_idx,
    {
        let ghost prev_st = seq![a, b, c, d, e, f, g, h];
        let t1 = add32(
            add32(add32(add32(h, big_sigma1(e)), ch32(e, f, g)), SHA256_K[r_idx]),
            w[r_idx],
        );
        let t2 = add32(big_sigma0(a), maj32(a, b, c));
        h = g;
        g = f;
        f = e;
        e = add32(d, t1);
        d = c;
        c = b;
        b = a;
        a = add32(t1, t2);
        proof {
            assert(seq![a, b, c, d, e, f, g, h] =~= spec_round_step(prev_st, SHA256_K@[r_idx as int], w@[r_idx as int]));
        }
        r_idx = r_idx + 1;
    }

    proof {
        lemma_rounds_len(state@, w@, 0);
        assert(seq![a, b, c, d, e, f, g, h] == spec_rounds(state@, w@, 0));
    }
    let out: [u32; 8] = [
        add32(state[0], a),
        add32(state[1], b),
        add32(state[2], c),
        add32(state[3], d),
        add32(state[4], e),
        add32(state[5], f),
        add32(state[6], g),
        add32(state[7], h),
    ];
    proof {
        assert(out@ =~= spec_compress_block(state@, block@));
    }
    out
}

pub open spec fn spec_compress_blocks(state: Seq<u32>, padded: Seq<u8>, offset: nat) -> Seq<u32>
    recommends
        state.len() == 8,
        padded.len() % 64 == 0,
        offset <= padded.len(),
        offset % 64 == 0,
    decreases padded.len() - offset,
{
    if offset + 64 > padded.len() {
        state
    } else {
        let next = spec_compress_block(state, padded.subrange(offset as int, (offset + 64) as int));
        spec_compress_blocks(next, padded, offset + 64)
    }
}

pub open spec fn spec_zero_pad_count(msg_len: nat) -> nat {
    let rem = (msg_len + 1) % 64;
    if rem <= 56 {
        (56 - rem) as nat
    } else {
        (120 - rem) as nat
    }
}

pub open spec fn spec_u64_be_bytes(bits: u64) -> Seq<u8> {
    seq![
        ((bits >> 56u64) & 0xffu64) as u8,
        ((bits >> 48u64) & 0xffu64) as u8,
        ((bits >> 40u64) & 0xffu64) as u8,
        ((bits >> 32u64) & 0xffu64) as u8,
        ((bits >> 24u64) & 0xffu64) as u8,
        ((bits >> 16u64) & 0xffu64) as u8,
        ((bits >> 8u64) & 0xffu64) as u8,
        (bits & 0xffu64) as u8,
    ]
}

pub open spec fn spec_pad_message(msg: Seq<u8>) -> Seq<u8>
    recommends
        msg.len() <= 0x1fff_ffff_ffff_ffff,
{
    let z = spec_zero_pad_count(msg.len());
    let zeros = Seq::new(z, |_i: int| 0u8);
    let bit_len: u64 = ((msg.len() as u64) * 8u64) as u64;
    msg.push(0x80u8) + zeros + spec_u64_be_bytes(bit_len)
}

pub proof fn lemma_pad_message_multiple_of_64(msg: Seq<u8>)
    requires
        msg.len() <= 0x0fff_ffff,
    ensures
        spec_pad_message(msg).len() == msg.len() + 1 + spec_zero_pad_count(msg.len()) + 8,
        spec_pad_message(msg).len() % 64 == 0,
        spec_pad_message(msg).len() >= 64,
{
    let m = msg.len();
    let rem = (m + 1) % 64;
    let z = spec_zero_pad_count(m);
    assert(spec_u64_be_bytes(((m as u64) * 8u64) as u64).len() == 8);
    if rem <= 56 {
        assert(z == 56 - rem);
        assert((m + 1 + z + 8) % 64 == 0);
    } else {
        assert(z == 120 - rem);
        assert((m + 1 + z + 8) % 64 == 0);
    }
}

pub open spec fn spec_words_to_digest(words: Seq<u32>) -> Seq<u8>
    recommends
        words.len() == 8,
{
    Seq::new(32, |i: int| {
        let w = words[i / 4];
        let lane = i % 4;
        if lane == 0 {
            ((w >> 24u32) & 0xffu32) as u8
        } else if lane == 1 {
            ((w >> 16u32) & 0xffu32) as u8
        } else if lane == 2 {
            ((w >> 8u32) & 0xffu32) as u8
        } else {
            (w & 0xffu32) as u8
        }
    })
}

pub open spec fn spec_sha256(msg: Seq<u8>) -> Seq<u8>
    recommends
        msg.len() <= 0x0fff_ffff,
{
    let padded = spec_pad_message(msg);
    let final_words = spec_compress_blocks(SHA256_IV@, padded, 0);
    spec_words_to_digest(final_words)
}

pub proof fn lemma_compress_blocks_len(state: Seq<u32>, padded: Seq<u8>, offset: nat)
    requires
        state.len() == 8,
        padded.len() % 64 == 0,
        offset <= padded.len(),
        offset % 64 == 0,
    ensures
        spec_compress_blocks(state, padded, offset).len() == 8,
    decreases padded.len() - offset,
{
    if offset + 64 <= padded.len() {
        let next = spec_compress_block(state, padded.subrange(offset as int, (offset + 64) as int));
        lemma_compress_blocks_len(next, padded, offset + 64);
    }
}

/// Maximum single WebAuthn buffer hashed (`clientDataJSON` or `rpId`): 256 MiB (`0x0fff_ffff`).
pub const MAX_SHA256_INPUT_LEN: usize = 0x0fff_ffff;

pub fn sha256(msg: &[u8]) -> (digest: [u8; 32])
    requires
        msg@.len() <= MAX_SHA256_INPUT_LEN,
    ensures
        digest@ =~= spec_sha256(msg@),
{
    let m_len: usize = msg.len();
    let rem: usize = (m_len + 1) % 64;
    let z: usize = if rem <= 56 { 56 - rem } else { 120 - rem };
    let total_len: usize = m_len + 1 + z + 8;

    let mut padded: Vec<u8> = Vec::with_capacity(total_len);
    let mut idx: usize = 0;
    while idx < m_len
        invariant
            0 <= idx <= m_len,
            m_len == msg@.len(),
            padded@.len() == idx,
            forall|k: int| 0 <= k < idx ==> padded@[k] == msg@[k],
        decreases m_len - idx,
    {
        padded.push(msg[idx]);
        idx = idx + 1;
    }
    proof {
        assert(padded@ =~= msg@);
    }
    padded.push(0x80u8);

    let ghost after_80 = padded@;
    let mut z_idx: usize = 0;
    while z_idx < z
        invariant
            0 <= z_idx <= z,
            z as nat == spec_zero_pad_count(msg@.len()),
            padded@.len() == msg@.len() + 1 + z_idx,
            after_80 == msg@.push(0x80u8),
            padded@ =~= after_80 + Seq::new(z_idx as nat, |_i: int| 0u8),
        decreases z - z_idx,
    {
        padded.push(0u8);
        z_idx = z_idx + 1;
        proof {
            assert(padded@ =~= after_80 + Seq::new(z_idx as nat, |_i: int| 0u8));
        }
    }

    let bit_len: u64 = (m_len as u64) * 8u64;
    let b0: u8 = ((bit_len >> 56u64) & 0xffu64) as u8;
    let b1: u8 = ((bit_len >> 48u64) & 0xffu64) as u8;
    let b2: u8 = ((bit_len >> 40u64) & 0xffu64) as u8;
    let b3: u8 = ((bit_len >> 32u64) & 0xffu64) as u8;
    let b4: u8 = ((bit_len >> 24u64) & 0xffu64) as u8;
    let b5: u8 = ((bit_len >> 16u64) & 0xffu64) as u8;
    let b6: u8 = ((bit_len >> 8u64) & 0xffu64) as u8;
    let b7: u8 = (bit_len & 0xffu64) as u8;
    padded.push(b0);
    padded.push(b1);
    padded.push(b2);
    padded.push(b3);
    padded.push(b4);
    padded.push(b5);
    padded.push(b6);
    padded.push(b7);

    proof {
        lemma_pad_message_multiple_of_64(msg@);
        assert(padded@ =~= spec_pad_message(msg@));
    }

    let mut state: [u32; 8] = SHA256_IV;
    let mut off: usize = 0;
    while off < padded.len()
        invariant
            0 <= off <= padded@.len(),
            off % 64 == 0,
            padded@ == spec_pad_message(msg@),
            padded@.len() % 64 == 0,
            spec_compress_blocks(state@, padded@, off as nat)
                == spec_compress_blocks(SHA256_IV@, padded@, 0),
        decreases padded@.len() - off,
    {
        let block_slice: &[u8] = &padded[off..off + 64];
        proof {
            assert(block_slice@ =~= padded@.subrange(off as int, (off + 64) as int));
        }
        state = compress_block(&state, block_slice);
        off = off + 64;
    }

    proof {
        lemma_compress_blocks_len(SHA256_IV@, padded@, 0);
        assert(state@ == spec_compress_blocks(SHA256_IV@, padded@, 0));
    }

    let mut digest: [u8; 32] = [0u8; 32];
    let mut w_idx: usize = 0;
    while w_idx < 8
        invariant
            0 <= w_idx <= 8,
            state@ == spec_compress_blocks(SHA256_IV@, padded@, 0),
            forall|k: int| 0 <= k < (4 * w_idx) as int ==> digest@[k] == spec_words_to_digest(state@)[k],
        decreases 8 - w_idx,
    {
        let w = state[w_idx];
        digest[4 * w_idx] = ((w >> 24u32) & 0xffu32) as u8;
        digest[4 * w_idx + 1] = ((w >> 16u32) & 0xffu32) as u8;
        digest[4 * w_idx + 2] = ((w >> 8u32) & 0xffu32) as u8;
        digest[4 * w_idx + 3] = (w & 0xffu32) as u8;
        w_idx = w_idx + 1;
    }

    proof {
        assert(digest@ =~= spec_sha256(msg@));
    }
    digest
}

/// Constant-structure 32-byte digest comparison (`r == true <==> a@ =~= b@`).
pub fn digests_equal(a: &[u8; 32], b: &[u8; 32]) -> (r: bool)
    ensures
        r <==> (a@ =~= b@),
{
    let mut diff: u8 = 0u8;
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> a@[k] == b@[k]),
        decreases 32 - i,
    {
        let x: u8 = a[i] ^ b[i];
        let prev: u8 = diff;
        let next: u8 = prev | x;
        proof {
            let ai = a@[i as int];
            let bi = b@[i as int];
            assert(((prev | (ai ^ bi)) == 0u8) <==> (prev == 0u8 && ai == bi)) by (bit_vector);
        }
        diff = next;
        i = i + 1;
    }
    diff == 0u8
}

} // verus!
