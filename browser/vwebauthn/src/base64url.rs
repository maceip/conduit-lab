//! Formally verified RFC 4648 §5 Base64url (unpadded) codec (`vwebauthn::base64url`).
//!
//! WebAuthn Level 3 §5.8.1 & §13.4.4 require `CollectedClientData.challenge` to be encoded
//! using unpadded RFC 4648 §5 Base64url (`A-Z`, `a-z`, `0-9`, `-`, `_`, zero `=` padding).
//! Non-canonical trailing bits in 2-character or 3-character final quanta are rejected so
//! distinct challenge strings can never collide on the same decoded byte vector!

use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Base64UrlError {
    InvalidLengthMod4Equals1,
    InvalidAlphabetByte,
    PaddingForbidden,
    NonCanonicalTrailingBits,
}

pub open spec fn spec_b64url_encode_sextet(v: u8) -> u8 {
    if v < 26 {
        (0x41u8 + v) as u8
    } else if v < 52 {
        (0x61u8 + (v - 26u8)) as u8
    } else if v < 62 {
        (0x30u8 + (v - 52u8)) as u8
    } else if v == 62 {
        0x2du8 // '-'
    } else {
        0x5fu8 // '_'
    }
}

#[inline]
pub fn b64url_encode_sextet(v: u8) -> (c: u8)
    requires
        v < 64,
    ensures
        c == spec_b64url_encode_sextet(v),
{
    if v < 26 {
        0x41u8 + v
    } else if v < 52 {
        0x61u8 + (v - 26u8)
    } else if v < 62 {
        0x30u8 + (v - 52u8)
    } else if v == 62 {
        0x2du8
    } else {
        0x5fu8
    }
}

pub open spec fn spec_b64url_decode_char(c: u8) -> Result<u8, Base64UrlError> {
    if c == 0x3du8 {
        Err(Base64UrlError::PaddingForbidden)
    } else if 0x41u8 <= c && c <= 0x5au8 {
        Ok((c - 0x41u8) as u8)
    } else if 0x61u8 <= c && c <= 0x7au8 {
        Ok((c - 0x61u8 + 26u8) as u8)
    } else if 0x30u8 <= c && c <= 0x39u8 {
        Ok((c - 0x30u8 + 52u8) as u8)
    } else if c == 0x2du8 {
        Ok(62u8)
    } else if c == 0x5fu8 {
        Ok(63u8)
    } else {
        Err(Base64UrlError::InvalidAlphabetByte)
    }
}

#[inline]
pub fn b64url_decode_char(c: u8) -> (r: Result<u8, Base64UrlError>)
    ensures
        r == spec_b64url_decode_char(c),
        match r {
            Ok(v) => v < 64,
            Err(_) => true,
        },
{
    if c == 0x3du8 {
        Err(Base64UrlError::PaddingForbidden)
    } else if 0x41u8 <= c && c <= 0x5au8 {
        Ok(c - 0x41u8)
    } else if 0x61u8 <= c && c <= 0x7au8 {
        Ok(c - 0x61u8 + 26u8)
    } else if 0x30u8 <= c && c <= 0x39u8 {
        Ok(c - 0x30u8 + 52u8)
    } else if c == 0x2du8 {
        Ok(62u8)
    } else if c == 0x5fu8 {
        Ok(63u8)
    } else {
        Err(Base64UrlError::InvalidAlphabetByte)
    }
}

/// Every 6-bit value roundtrips uniquely through the RFC 4648 §5 alphabet.
pub proof fn lemma_sextet_roundtrip(v: u8)
    requires
        v < 64,
    ensures
        spec_b64url_decode_char(spec_b64url_encode_sextet(v)) == Ok::<u8, Base64UrlError>(v),
{
}

/// Every valid Base64url character re-encodes to itself (canonical alphabet bijection).
pub proof fn lemma_char_canonical(c: u8, v: u8)
    requires
        spec_b64url_decode_char(c) == Ok::<u8, Base64UrlError>(v),
    ensures
        v < 64,
        spec_b64url_encode_sextet(v) == c,
{
}

pub open spec fn spec_encode_base64url_from(data: Seq<u8>, pos: nat) -> Seq<u8>
    decreases data.len() - pos,
{
    if pos >= data.len() {
        Seq::empty()
    } else if data.len() - pos == 1 {
        let b0 = data[pos as int];
        seq![
            spec_b64url_encode_sextet(b0 >> 2u8),
            spec_b64url_encode_sextet((b0 & 0x03u8) << 4u8),
        ]
    } else if data.len() - pos == 2 {
        let b0 = data[pos as int];
        let b1 = data[(pos + 1) as int];
        seq![
            spec_b64url_encode_sextet(b0 >> 2u8),
            spec_b64url_encode_sextet(((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)),
            spec_b64url_encode_sextet((b1 & 0x0fu8) << 2u8),
        ]
    } else {
        let b0 = data[pos as int];
        let b1 = data[(pos + 1) as int];
        let b2 = data[(pos + 2) as int];
        let q = seq![
            spec_b64url_encode_sextet(b0 >> 2u8),
            spec_b64url_encode_sextet(((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)),
            spec_b64url_encode_sextet(((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)),
            spec_b64url_encode_sextet(b2 & 0x3fu8),
        ];
        q + spec_encode_base64url_from(data, pos + 3)
    }
}

pub open spec fn spec_encode_base64url(data: Seq<u8>) -> Seq<u8> {
    spec_encode_base64url_from(data, 0)
}

pub open spec fn spec_decode_base64url_from(enc: Seq<u8>, pos: nat) -> Result<Seq<u8>, Base64UrlError>
    decreases enc.len() - pos,
{
    if pos >= enc.len() {
        Ok(Seq::empty())
    } else if enc.len() - pos == 1 {
        Err(Base64UrlError::InvalidLengthMod4Equals1)
    } else if enc.len() - pos == 2 {
        match spec_b64url_decode_char(enc[pos as int]) {
            Err(e) => Err(e),
            Ok(s0) => match spec_b64url_decode_char(enc[(pos + 1) as int]) {
                Err(e) => Err(e),
                Ok(s1) => {
                    if (s1 & 0x0fu8) != 0u8 {
                        Err(Base64UrlError::NonCanonicalTrailingBits)
                    } else {
                        Ok(seq![((s0 << 2u8) | (s1 >> 4u8)) as u8])
                    }
                }
            },
        }
    } else if enc.len() - pos == 3 {
        match spec_b64url_decode_char(enc[pos as int]) {
            Err(e) => Err(e),
            Ok(s0) => match spec_b64url_decode_char(enc[(pos + 1) as int]) {
                Err(e) => Err(e),
                Ok(s1) => match spec_b64url_decode_char(enc[(pos + 2) as int]) {
                    Err(e) => Err(e),
                    Ok(s2) => {
                        if (s2 & 0x03u8) != 0u8 {
                            Err(Base64UrlError::NonCanonicalTrailingBits)
                        } else {
                            Ok(seq![
                                ((s0 << 2u8) | (s1 >> 4u8)) as u8,
                                (((s1 & 0x0fu8) << 4u8) | (s2 >> 2u8)) as u8,
                            ])
                        }
                    }
                },
            },
        }
    } else {
        match spec_b64url_decode_char(enc[pos as int]) {
            Err(e) => Err(e),
            Ok(s0) => match spec_b64url_decode_char(enc[(pos + 1) as int]) {
                Err(e) => Err(e),
                Ok(s1) => match spec_b64url_decode_char(enc[(pos + 2) as int]) {
                    Err(e) => Err(e),
                    Ok(s2) => match spec_b64url_decode_char(enc[(pos + 3) as int]) {
                        Err(e) => Err(e),
                        Ok(s3) => match spec_decode_base64url_from(enc, pos + 4) {
                            Err(e) => Err(e),
                            Ok(rest) => {
                                let trip = seq![
                                    ((s0 << 2u8) | (s1 >> 4u8)) as u8,
                                    (((s1 & 0x0fu8) << 4u8) | (s2 >> 2u8)) as u8,
                                    (((s2 & 0x03u8) << 6u8) | s3) as u8,
                                ];
                                Ok(trip + rest)
                            }
                        },
                    },
                },
            },
        }
    }
}

pub open spec fn spec_decode_base64url(enc: Seq<u8>) -> Result<Seq<u8>, Base64UrlError> {
    spec_decode_base64url_from(enc, 0)
}

proof fn lemma_quantum_1_bits(b0: u8)
    ensures
        (b0 >> 2u8) < 64u8,
        ((b0 & 0x03u8) << 4u8) < 64u8,
        ((((b0 & 0x03u8) << 4u8) & 0x0fu8) == 0u8),
        ((((b0 >> 2u8) << 2u8) | (((b0 & 0x03u8) << 4u8) >> 4u8)) == b0),
{
    assert((b0 >> 2u8) < 64u8
        && ((b0 & 0x03u8) << 4u8) < 64u8
        && ((((b0 & 0x03u8) << 4u8) & 0x0fu8) == 0u8)
        && ((((b0 >> 2u8) << 2u8) | (((b0 & 0x03u8) << 4u8) >> 4u8)) == b0)) by (bit_vector);
}

proof fn lemma_quantum_2_bits(b0: u8, b1: u8)
    ensures
        (b0 >> 2u8) < 64u8,
        (((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) < 64u8,
        ((b1 & 0x0fu8) << 2u8) < 64u8,
        ((((b1 & 0x0fu8) << 2u8) & 0x03u8) == 0u8),
        ((((b0 >> 2u8) << 2u8) | ((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) >> 4u8)) == b0),
        (((((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) & 0x0fu8) << 4u8) | (((b1 & 0x0fu8) << 2u8) >> 2u8)) == b1),
{
    assert((b0 >> 2u8) < 64u8
        && (((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) < 64u8
        && ((b1 & 0x0fu8) << 2u8) < 64u8
        && ((((b1 & 0x0fu8) << 2u8) & 0x03u8) == 0u8)
        && ((((b0 >> 2u8) << 2u8) | ((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) >> 4u8)) == b0)
        && (((((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) & 0x0fu8) << 4u8) | (((b1 & 0x0fu8) << 2u8) >> 2u8)) == b1)) by (bit_vector);
}

proof fn lemma_quantum_3_bits(b0: u8, b1: u8, b2: u8)
    ensures
        (b0 >> 2u8) < 64u8,
        (((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) < 64u8,
        (((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)) < 64u8,
        (b2 & 0x3fu8) < 64u8,
        ((((b0 >> 2u8) << 2u8) | ((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) >> 4u8)) == b0),
        (((((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) & 0x0fu8) << 4u8) | ((((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)) >> 2u8)) == b1),
        (((((((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)) & 0x03u8) << 6u8) | (b2 & 0x3fu8)) == b2),
{
    assert((b0 >> 2u8) < 64u8
        && (((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) < 64u8
        && (((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)) < 64u8
        && (b2 & 0x3fu8) < 64u8
        && ((((b0 >> 2u8) << 2u8) | ((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) >> 4u8)) == b0)
        && (((((((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)) & 0x0fu8) << 4u8) | ((((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)) >> 2u8)) == b1)
        && (((((((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)) & 0x03u8) << 6u8) | (b2 & 0x3fu8)) == b2)) by (bit_vector);
}

proof fn lemma_decode_prepend_quad(q: Seq<u8>, tail: Seq<u8>, pos: nat)
    requires
        q.len() == 4,
        pos <= tail.len(),
    ensures
        spec_decode_base64url_from(q + tail, 0) == match (
            spec_b64url_decode_char(q[0]),
            spec_b64url_decode_char(q[1]),
            spec_b64url_decode_char(q[2]),
            spec_b64url_decode_char(q[3]),
        ) {
            (Ok(s0), Ok(s1), Ok(s2), Ok(s3)) => match spec_decode_base64url_from(q + tail, 4) {
                Ok(rest) => Ok(seq![
                    ((s0 << 2u8) | (s1 >> 4u8)) as u8,
                    (((s1 & 0x0fu8) << 4u8) | (s2 >> 2u8)) as u8,
                    (((s2 & 0x03u8) << 6u8) | s3) as u8,
                ] + rest),
                Err(e) => Err(e),
            },
            (Err(e), _, _, _) => Err(e),
            (Ok(_), Err(e), _, _) => Err(e),
            (Ok(_), Ok(_), Err(e), _) => Err(e),
            (Ok(_), Ok(_), Ok(_), Err(e)) => Err(e),
        },
{
}

proof fn lemma_decode_shift_offset(prefix: Seq<u8>, suffix: Seq<u8>, pos: nat)
    requires
        pos <= suffix.len(),
    ensures
        spec_decode_base64url_from(prefix + suffix, prefix.len() + pos)
            == spec_decode_base64url_from(suffix, pos),
    decreases suffix.len() - pos,
{
    let rem = suffix.len() - pos;
    let combined = prefix + suffix;
    let cpos = prefix.len() + pos;
    assert(combined.len() - cpos == rem);
    if rem >= 2 {
        assert(combined[cpos as int] == suffix[pos as int]);
        assert(combined[(cpos + 1) as int] == suffix[(pos + 1) as int]);
    }
    if rem >= 3 {
        assert(combined[(cpos + 2) as int] == suffix[(pos + 2) as int]);
    }
    if rem >= 4 {
        assert(combined[(cpos + 3) as int] == suffix[(pos + 3) as int]);
        lemma_decode_shift_offset(prefix, suffix, pos + 4);
    }
}

proof fn lemma_encode_decode_roundtrip_from(data: Seq<u8>, pos: nat)
    requires
        pos <= data.len(),
    ensures
        spec_decode_base64url_from(spec_encode_base64url_from(data, pos), 0)
            == Ok::<Seq<u8>, Base64UrlError>(data.subrange(pos as int, data.len() as int)),
    decreases data.len() - pos,
{
    let rem = data.len() - pos;
    if rem == 0 {
        assert(data.subrange(pos as int, data.len() as int) =~= Seq::empty());
    } else if rem == 1 {
        let b0 = data[pos as int];
        lemma_quantum_1_bits(b0);
        lemma_sextet_roundtrip(b0 >> 2u8);
        lemma_sextet_roundtrip((b0 & 0x03u8) << 4u8);
        assert(seq![b0] =~= data.subrange(pos as int, data.len() as int));
    } else if rem == 2 {
        let b0 = data[pos as int];
        let b1 = data[(pos + 1) as int];
        lemma_quantum_2_bits(b0, b1);
        lemma_sextet_roundtrip(b0 >> 2u8);
        lemma_sextet_roundtrip(((b0 & 0x03u8) << 4u8) | (b1 >> 4u8));
        lemma_sextet_roundtrip((b1 & 0x0fu8) << 2u8);
        assert(seq![b0, b1] =~= data.subrange(pos as int, data.len() as int));
    } else {
        let b0 = data[pos as int];
        let b1 = data[(pos + 1) as int];
        let b2 = data[(pos + 2) as int];
        lemma_quantum_3_bits(b0, b1, b2);
        lemma_sextet_roundtrip(b0 >> 2u8);
        lemma_sextet_roundtrip(((b0 & 0x03u8) << 4u8) | (b1 >> 4u8));
        lemma_sextet_roundtrip(((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8));
        lemma_sextet_roundtrip(b2 & 0x3fu8);
        let q = seq![
            spec_b64url_encode_sextet(b0 >> 2u8),
            spec_b64url_encode_sextet(((b0 & 0x03u8) << 4u8) | (b1 >> 4u8)),
            spec_b64url_encode_sextet(((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8)),
            spec_b64url_encode_sextet(b2 & 0x3fu8),
        ];
        let tail = spec_encode_base64url_from(data, pos + 3);
        lemma_encode_decode_roundtrip_from(data, pos + 3);
        lemma_decode_shift_offset(q, tail, 0);
        lemma_decode_prepend_quad(q, tail, 0);
        assert(seq![b0, b1, b2] + data.subrange((pos + 3) as int, data.len() as int)
            =~= data.subrange(pos as int, data.len() as int));
    }
}

/// Theorem: For any byte sequence `data`, encoding to unpadded Base64url and decoding
/// recovers the exact original byte sequence (`decode(encode(data)) == Ok(data)`).
pub proof fn theorem_base64url_encode_decode_roundtrip(data: Seq<u8>)
    ensures
        spec_decode_base64url(spec_encode_base64url(data)) == Ok::<Seq<u8>, Base64UrlError>(data),
{
    lemma_encode_decode_roundtrip_from(data, 0);
    assert(data.subrange(0, data.len() as int) =~= data);
}

pub const MAX_BASE64URL_INPUT: usize = 0x1fff_ffff;

pub fn encode_base64url(data: &[u8]) -> (out: Vec<u8>)
    requires
        data@.len() <= MAX_BASE64URL_INPUT,
    ensures
        out@ =~= spec_encode_base64url(data@),
{
    let n: usize = data.len();
    let mut out: Vec<u8> = Vec::new();
    let mut pos: usize = 0;
    while pos + 3 <= n
        invariant
            0 <= pos <= n,
            n == data@.len(),
            n <= MAX_BASE64URL_INPUT,
            out@ + spec_encode_base64url_from(data@, pos as nat) =~= spec_encode_base64url_from(data@, 0),
        decreases n - pos,
    {
        let b0 = data[pos];
        let b1 = data[pos + 1];
        let b2 = data[pos + 2];
        proof {
            lemma_quantum_3_bits(b0, b1, b2);
        }
        let c0 = b64url_encode_sextet(b0 >> 2u8);
        let c1 = b64url_encode_sextet(((b0 & 0x03u8) << 4u8) | (b1 >> 4u8));
        let c2 = b64url_encode_sextet(((b1 & 0x0fu8) << 2u8) | (b2 >> 6u8));
        let c3 = b64url_encode_sextet(b2 & 0x3fu8);
        let ghost prev_out = out@;
        out.push(c0);
        out.push(c1);
        out.push(c2);
        out.push(c3);
        pos = pos + 3;
        proof {
            let q = seq![c0, c1, c2, c3];
            assert(out@ =~= prev_out + q);
            assert((prev_out + q) + spec_encode_base64url_from(data@, pos as nat)
                =~= prev_out + (q + spec_encode_base64url_from(data@, pos as nat)));
        }
    }

    let rem: usize = n - pos;
    if rem == 1 {
        let b0 = data[pos];
        proof {
            lemma_quantum_1_bits(b0);
        }
        let ghost prev_out = out@;
        let c0 = b64url_encode_sextet(b0 >> 2u8);
        let c1 = b64url_encode_sextet((b0 & 0x03u8) << 4u8);
        out.push(c0);
        out.push(c1);
        proof {
            assert(out@ =~= prev_out + seq![c0, c1]);
        }
    } else if rem == 2 {
        let b0 = data[pos];
        let b1 = data[pos + 1];
        proof {
            lemma_quantum_2_bits(b0, b1);
        }
        let ghost prev_out = out@;
        let c0 = b64url_encode_sextet(b0 >> 2u8);
        let c1 = b64url_encode_sextet(((b0 & 0x03u8) << 4u8) | (b1 >> 4u8));
        let c2 = b64url_encode_sextet((b1 & 0x0fu8) << 2u8);
        out.push(c0);
        out.push(c1);
        out.push(c2);
        proof {
            assert(out@ =~= prev_out + seq![c0, c1, c2]);
        }
    } else {
        proof {
            assert(rem == 0);
            assert(out@ + Seq::<u8>::empty() =~= out@);
        }
    }
    out
}

pub fn decode_base64url(enc: &[u8]) -> (res: Result<Vec<u8>, Base64UrlError>)
    ensures
        match (res, spec_decode_base64url(enc@)) {
            (Ok(v), Ok(sv)) => v@ =~= sv,
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let n: usize = enc.len();
    let mut out: Vec<u8> = Vec::new();
    let mut pos: usize = 0;

    while n - pos >= 4
        invariant
            0 <= pos <= n,
            n == enc@.len(),
            spec_decode_base64url_from(enc@, 0) == match spec_decode_base64url_from(enc@, pos as nat) {
                Ok(rest) => Ok(out@ + rest),
                Err(e) => Err(e),
            },
        decreases n - pos,
    {
        let s0 = match b64url_decode_char(enc[pos]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let s1 = match b64url_decode_char(enc[pos + 1]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let s2 = match b64url_decode_char(enc[pos + 2]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let s3 = match b64url_decode_char(enc[pos + 3]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let b0: u8 = (s0 << 2u8) | (s1 >> 4u8);
        let b1: u8 = ((s1 & 0x0fu8) << 4u8) | (s2 >> 2u8);
        let b2: u8 = ((s2 & 0x03u8) << 6u8) | s3;
        let ghost prev_out = out@;
        out.push(b0);
        out.push(b1);
        out.push(b2);
        pos = pos + 4;
        proof {
            let trip = seq![b0, b1, b2];
            assert(out@ =~= prev_out + trip);
            match spec_decode_base64url_from(enc@, pos as nat) {
                Ok(rest) => {
                    assert(prev_out + (trip + rest) =~= (prev_out + trip) + rest);
                }
                Err(_) => {}
            }
        }
    }

    let rem: usize = n - pos;
    if rem == 0 {
        proof {
            assert(out@ + Seq::<u8>::empty() =~= out@);
        }
        Ok(out)
    } else if rem == 1 {
        Err(Base64UrlError::InvalidLengthMod4Equals1)
    } else if rem == 2 {
        let s0 = match b64url_decode_char(enc[pos]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let s1 = match b64url_decode_char(enc[pos + 1]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if (s1 & 0x0fu8) != 0u8 {
            return Err(Base64UrlError::NonCanonicalTrailingBits);
        }
        let b0: u8 = (s0 << 2u8) | (s1 >> 4u8);
        let ghost prev_out = out@;
        out.push(b0);
        proof {
            assert(out@ =~= prev_out + seq![b0]);
        }
        Ok(out)
    } else {
        let s0 = match b64url_decode_char(enc[pos]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let s1 = match b64url_decode_char(enc[pos + 1]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let s2 = match b64url_decode_char(enc[pos + 2]) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if (s2 & 0x03u8) != 0u8 {
            return Err(Base64UrlError::NonCanonicalTrailingBits);
        }
        let b0: u8 = (s0 << 2u8) | (s1 >> 4u8);
        let b1: u8 = ((s1 & 0x0fu8) << 4u8) | (s2 >> 2u8);
        let ghost prev_out = out@;
        out.push(b0);
        out.push(b1);
        proof {
            assert(out@ =~= prev_out + seq![b0, b1]);
        }
        Ok(out)
    }
}

} // verus!
