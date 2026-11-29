//! Formally verified RFC 8949 §4.2 Deterministic CBOR & RFC 9052/9053 `COSE_Key` Decoder (`vwebauthn::cbor`).
//!
//! Enforces CTAP2 / WebAuthn canonical CBOR encoding invariants:
//! 1. Minimal-length argument encoding (`ai < 24` for `< 24`, `24` for `24..=255`, `25` for
//!    `256..=65535`, `26` for `65536..=0xffff_ffff`); overlong integer headers are rejected.
//! 2. Indefinite-length items (`ai == 31`) are forbidden.
//! 3. Strict cursor progress (`pos < next_pos <= bytes.len()`) and Vest-style prefix security
//!    (`lemma_cbor_head_prefix_secure`, `lemma_cbor_bstr_prefix_secure`) so concatenated
//!    `credentialPublicKey || extensions` inside `authenticatorData` parses unambiguously.
//! 4. `COSE_Key` (`ES256` EC2 P-256 `alg = -7` & `EdDSA` OKP Ed25519 `alg = -8`) key-type,
//!    curve, coordinate-length, non-zero coordinate, and duplicate-label rejection.

use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CborError {
    UnexpectedEof,
    IndefiniteLengthForbidden,
    UnsupportedAdditionalInfo,
    NonCanonicalIntegerEncoding,
    UnexpectedMajorType,
    DuplicateMapKey,
    MissingRequiredCoseLabel,
    UnsupportedCoseKeyType,
    UnsupportedCoseAlgorithm,
    UnsupportedCoseCurve,
    AlgorithmNotAllowedByPolicy,
    InvalidCoordinateLength,
    DegenerateAllZeroCoordinate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoseAlg {
    Es256, // COSE alg = -7 (ECDSA w/ SHA-256 over P-256)
    EdDsa, // COSE alg = -8 (Ed25519)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CosePublicKey {
    Es256 { x: [u8; 32], y: [u8; 32] },
    Ed25519 { x: [u8; 32] },
}

pub ghost enum SpecCosePublicKey {
    Es256 { x: Seq<u8>, y: Seq<u8> },
    Ed25519 { x: Seq<u8> },
}

/// Decodes `(major_type, argument_value, next_pos)` from `bytes[pos..]`, enforcing RFC 8949 §4.2
/// shortest-form canonical argument encoding up to 32-bit lengths/values.
pub open spec fn spec_decode_cbor_head(
    bytes: Seq<u8>,
    pos: nat,
) -> Result<(u8, u64, nat), CborError> {
    if pos >= bytes.len() {
        Err(CborError::UnexpectedEof)
    } else {
        let ib = bytes[pos as int];
        let major: u8 = ib >> 5u8;
        let ai: u8 = ib & 0x1fu8;
        if ai < 24u8 {
            Ok((major, ai as u64, pos + 1))
        } else if ai == 24u8 {
            if pos + 2 > bytes.len() {
                Err(CborError::UnexpectedEof)
            } else {
                let v = bytes[(pos + 1) as int] as u64;
                if v < 24u64 {
                    Err(CborError::NonCanonicalIntegerEncoding)
                } else {
                    Ok((major, v, pos + 2))
                }
            }
        } else if ai == 25u8 {
            if pos + 3 > bytes.len() {
                Err(CborError::UnexpectedEof)
            } else {
                let v = ((bytes[(pos + 1) as int] as u64) << 8u64)
                    | (bytes[(pos + 2) as int] as u64);
                if v < 256u64 {
                    Err(CborError::NonCanonicalIntegerEncoding)
                } else {
                    Ok((major, v, pos + 3))
                }
            }
        } else if ai == 26u8 {
            if pos + 5 > bytes.len() {
                Err(CborError::UnexpectedEof)
            } else {
                let v = ((bytes[(pos + 1) as int] as u64) << 24u64)
                    | ((bytes[(pos + 2) as int] as u64) << 16u64)
                    | ((bytes[(pos + 3) as int] as u64) << 8u64)
                    | (bytes[(pos + 4) as int] as u64);
                if v < 65536u64 {
                    Err(CborError::NonCanonicalIntegerEncoding)
                } else {
                    Ok((major, v, pos + 5))
                }
            }
        } else if ai == 31u8 {
            Err(CborError::IndefiniteLengthForbidden)
        } else {
            Err(CborError::UnsupportedAdditionalInfo)
        }
    }
}

pub proof fn lemma_cbor_head_progress(bytes: Seq<u8>, pos: nat)
    ensures
        match spec_decode_cbor_head(bytes, pos) {
            Ok((major, arg, next_pos)) =>
                major < 8u8
                && arg <= 0xffff_ffffu64
                && pos < next_pos
                && next_pos <= bytes.len(),
            Err(_) => true,
        },
{
    if pos < bytes.len() {
        let ib = bytes[pos as int];
        assert((ib >> 5u8) < 8u8) by (bit_vector);
        let ai = ib & 0x1fu8;
        if ai == 25u8 && pos + 3 <= bytes.len() {
            let b1 = bytes[(pos + 1) as int];
            let b2 = bytes[(pos + 2) as int];
            assert((((b1 as u64) << 8u64) | (b2 as u64)) <= 0xffffu64) by (bit_vector);
        } else if ai == 26u8 && pos + 5 <= bytes.len() {
            let b1 = bytes[(pos + 1) as int];
            let b2 = bytes[(pos + 2) as int];
            let b3 = bytes[(pos + 3) as int];
            let b4 = bytes[(pos + 4) as int];
            assert(((((b1 as u64) << 24u64)
                | ((b2 as u64) << 16u64)
                | ((b3 as u64) << 8u64)
                | (b4 as u64))) <= 0xffff_ffffu64) by (bit_vector);
        }
    }
}

/// Vest-style prefix security: appending `suffix` to a buffer after a valid CBOR head never
/// changes the decoded `(major, arg, next_pos)`.
pub proof fn lemma_cbor_head_prefix_secure(
    bytes: Seq<u8>,
    suffix: Seq<u8>,
    pos: nat,
    major: u8,
    arg: u64,
    next_pos: nat,
)
    requires
        spec_decode_cbor_head(bytes, pos) == Ok::<(u8, u64, nat), CborError>((major, arg, next_pos)),
    ensures
        spec_decode_cbor_head(bytes + suffix, pos) == Ok::<(u8, u64, nat), CborError>((major, arg, next_pos)),
{
    let ext = bytes + suffix;
    assert(ext[pos as int] == bytes[pos as int]);
    let ai = bytes[pos as int] & 0x1fu8;
    if ai == 24u8 {
        assert(ext[(pos + 1) as int] == bytes[(pos + 1) as int]);
    } else if ai == 25u8 {
        assert(ext[(pos + 1) as int] == bytes[(pos + 1) as int]);
        assert(ext[(pos + 2) as int] == bytes[(pos + 2) as int]);
    } else if ai == 26u8 {
        assert(ext[(pos + 1) as int] == bytes[(pos + 1) as int]);
        assert(ext[(pos + 2) as int] == bytes[(pos + 2) as int]);
        assert(ext[(pos + 3) as int] == bytes[(pos + 3) as int]);
        assert(ext[(pos + 4) as int] == bytes[(pos + 4) as int]);
    }
}

pub fn decode_cbor_head(bytes: &[u8], pos: usize) -> (res: Result<(u8, u64, usize), CborError>)
    requires
        pos <= bytes@.len(),
    ensures
        match (res, spec_decode_cbor_head(bytes@, pos as nat)) {
            (Ok((m, a, np)), Ok((sm, sa, snp))) =>
                m == sm
                && a == sa
                && a <= 0xffff_ffffu64
                && (np as nat) == snp
                && m < 8u8
                && pos < np
                && np <= bytes@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    proof {
        lemma_cbor_head_progress(bytes@, pos as nat);
    }
    let n = bytes.len();
    if pos >= n {
        return Err(CborError::UnexpectedEof);
    }
    let ib = bytes[pos];
    let major: u8 = ib >> 5u8;
    let ai: u8 = ib & 0x1fu8;
    if ai < 24u8 {
        Ok((major, ai as u64, pos + 1))
    } else if ai == 24u8 {
        if n - pos < 2 {
            Err(CborError::UnexpectedEof)
        } else {
            let v: u64 = bytes[pos + 1] as u64;
            if v < 24u64 {
                Err(CborError::NonCanonicalIntegerEncoding)
            } else {
                Ok((major, v, pos + 2))
            }
        }
    } else if ai == 25u8 {
        if n - pos < 3 {
            Err(CborError::UnexpectedEof)
        } else {
            let v: u64 = ((bytes[pos + 1] as u64) << 8u64) | (bytes[pos + 2] as u64);
            if v < 256u64 {
                Err(CborError::NonCanonicalIntegerEncoding)
            } else {
                Ok((major, v, pos + 3))
            }
        }
    } else if ai == 26u8 {
        if n - pos < 5 {
            Err(CborError::UnexpectedEof)
        } else {
            let v: u64 = ((bytes[pos + 1] as u64) << 24u64)
                | ((bytes[pos + 2] as u64) << 16u64)
                | ((bytes[pos + 3] as u64) << 8u64)
                | (bytes[pos + 4] as u64);
            if v < 65536u64 {
                Err(CborError::NonCanonicalIntegerEncoding)
            } else {
                Ok((major, v, pos + 5))
            }
        }
    } else if ai == 31u8 {
        Err(CborError::IndefiniteLengthForbidden)
    } else {
        Err(CborError::UnsupportedAdditionalInfo)
    }
}

/// Decodes a signed 64-bit CBOR integer (Major 0 `0..=2^32-1` or Major 1 `-1 - n`).
pub open spec fn spec_decode_cbor_int(bytes: Seq<u8>, pos: nat) -> Result<(i64, nat), CborError> {
    match spec_decode_cbor_head(bytes, pos) {
        Err(e) => Err(e),
        Ok((major, arg, next_pos)) => {
            if major == 0u8 {
                Ok((arg as i64, next_pos))
            } else if major == 1u8 {
                Ok(((-1int - (arg as int)) as i64, next_pos))
            } else {
                Err(CborError::UnexpectedMajorType)
            }
        }
    }
}

pub fn decode_cbor_int(bytes: &[u8], pos: usize) -> (res: Result<(i64, usize), CborError>)
    requires
        pos <= bytes@.len(),
    ensures
        match (res, spec_decode_cbor_int(bytes@, pos as nat)) {
            (Ok((v, np)), Ok((sv, snp))) =>
                v == sv && (np as nat) == snp && pos < np && np <= bytes@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let (major, arg, np) = match decode_cbor_head(bytes, pos) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    if major == 0u8 {
        assert(arg <= 0xffff_ffffu64);
        Ok((arg as i64, np))
    } else if major == 1u8 {
        assert(arg <= 0xffff_ffffu64);
        Ok((-1i64 - (arg as i64), np))
    } else {
        Err(CborError::UnexpectedMajorType)
    }
}

/// Decodes a canonical CBOR byte string (`Major 2`) returning `(payload, next_pos)`.
pub open spec fn spec_decode_cbor_bstr(
    bytes: Seq<u8>,
    pos: nat,
) -> Result<(Seq<u8>, nat), CborError> {
    match spec_decode_cbor_head(bytes, pos) {
        Err(e) => Err(e),
        Ok((major, len, data_pos)) => {
            if major != 2u8 {
                Err(CborError::UnexpectedMajorType)
            } else if data_pos + (len as nat) > bytes.len() {
                Err(CborError::UnexpectedEof)
            } else {
                let end_pos = data_pos + (len as nat);
                Ok((bytes.subrange(data_pos as int, end_pos as int), end_pos))
            }
        }
    }
}

/// Vest-style prefix security on CBOR byte strings: appending trailing bytes never changes the
/// decoded byte slice or `end_pos`.
pub proof fn lemma_cbor_bstr_prefix_secure(
    bytes: Seq<u8>,
    suffix: Seq<u8>,
    pos: nat,
    payload: Seq<u8>,
    end_pos: nat,
)
    requires
        spec_decode_cbor_bstr(bytes, pos) == Ok::<(Seq<u8>, nat), CborError>((payload, end_pos)),
    ensures
        spec_decode_cbor_bstr(bytes + suffix, pos) == Ok::<(Seq<u8>, nat), CborError>((payload, end_pos)),
{
    match spec_decode_cbor_head(bytes, pos) {
        Ok((major, len, data_pos)) => {
            lemma_cbor_head_prefix_secure(bytes, suffix, pos, major, len, data_pos);
            let ext = bytes + suffix;
            assert(ext.subrange(data_pos as int, end_pos as int)
                =~= bytes.subrange(data_pos as int, end_pos as int));
        }
        Err(_) => {}
    }
}

pub fn decode_cbor_bstr(bytes: &[u8], pos: usize) -> (res: Result<(Vec<u8>, usize), CborError>)
    requires
        pos <= bytes@.len(),
    ensures
        match (res, spec_decode_cbor_bstr(bytes@, pos as nat)) {
            (Ok((v, np)), Ok((sv, snp))) =>
                v@ =~= sv && (np as nat) == snp && pos < np && np <= bytes@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let (major, len_u64, data_pos) = match decode_cbor_head(bytes, pos) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    if major != 2u8 {
        return Err(CborError::UnexpectedMajorType);
    }
    let rem = bytes.len() - data_pos;
    if len_u64 > (rem as u64) {
        return Err(CborError::UnexpectedEof);
    }
    let len: usize = len_u64 as usize;
    let end_pos: usize = data_pos + len;
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            data_pos + len == end_pos,
            end_pos <= bytes@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == bytes@[(data_pos as int) + k],
        decreases len - i,
    {
        out.push(bytes[data_pos + i]);
        i = i + 1;
    }
    proof {
        assert(out@ =~= bytes@.subrange(data_pos as int, end_pos as int));
    }
    Ok((out, end_pos))
}

pub open spec fn spec_all_zero_32(s: Seq<u8>) -> bool
    recommends
        s.len() == 32,
{
    forall|i: int| 0 <= i < 32 ==> s[i] == 0u8
}

pub fn is_all_zero_32(arr: &[u8; 32]) -> (r: bool)
    ensures
        r == spec_all_zero_32(arr@),
{
    let mut idx: usize = 0;
    while idx < 32
        invariant
            0 <= idx <= 32,
            forall|k: int| 0 <= k < idx ==> arr@[k] == 0u8,
        decreases 32 - idx,
    {
        if arr[idx] != 0u8 {
            return false;
        }
        idx = idx + 1;
    }
    true
}

pub ghost struct SpecCoseFields {
    pub kty: Option<i64>,
    pub alg: Option<i64>,
    pub crv: Option<i64>,
    pub x: Option<Seq<u8>>,
    pub y: Option<Seq<u8>>,
}

pub open spec fn spec_parse_cose_entries(
    bytes: Seq<u8>,
    pos: nat,
    rem_pairs: nat,
    acc: SpecCoseFields,
) -> Result<(SpecCoseFields, nat), CborError>
    recommends
        pos <= bytes.len(),
    decreases rem_pairs,
{
    if rem_pairs == 0 {
        Ok((acc, pos))
    } else {
        match spec_decode_cbor_int(bytes, pos) {
            Err(e) => Err(e),
            Ok((label, val_pos)) => {
                if label == 1i64 {
                    if acc.kty.is_some() {
                        Err(CborError::DuplicateMapKey)
                    } else {
                        match spec_decode_cbor_int(bytes, val_pos) {
                            Err(e) => Err(e),
                            Ok((v, np)) => spec_parse_cose_entries(
                                bytes,
                                np,
                                (rem_pairs - 1) as nat,
                                SpecCoseFields { kty: Some(v), ..acc },
                            ),
                        }
                    }
                } else if label == 3i64 {
                    if acc.alg.is_some() {
                        Err(CborError::DuplicateMapKey)
                    } else {
                        match spec_decode_cbor_int(bytes, val_pos) {
                            Err(e) => Err(e),
                            Ok((v, np)) => spec_parse_cose_entries(
                                bytes,
                                np,
                                (rem_pairs - 1) as nat,
                                SpecCoseFields { alg: Some(v), ..acc },
                            ),
                        }
                    }
                } else if label == -1i64 {
                    if acc.crv.is_some() {
                        Err(CborError::DuplicateMapKey)
                    } else {
                        match spec_decode_cbor_int(bytes, val_pos) {
                            Err(e) => Err(e),
                            Ok((v, np)) => spec_parse_cose_entries(
                                bytes,
                                np,
                                (rem_pairs - 1) as nat,
                                SpecCoseFields { crv: Some(v), ..acc },
                            ),
                        }
                    }
                } else if label == -2i64 {
                    if acc.x.is_some() {
                        Err(CborError::DuplicateMapKey)
                    } else {
                        match spec_decode_cbor_bstr(bytes, val_pos) {
                            Err(e) => Err(e),
                            Ok((b, np)) => spec_parse_cose_entries(
                                bytes,
                                np,
                                (rem_pairs - 1) as nat,
                                SpecCoseFields { x: Some(b), ..acc },
                            ),
                        }
                    }
                } else if label == -3i64 {
                    if acc.y.is_some() {
                        Err(CborError::DuplicateMapKey)
                    } else {
                        match spec_decode_cbor_bstr(bytes, val_pos) {
                            Err(e) => Err(e),
                            Ok((b, np)) => spec_parse_cose_entries(
                                bytes,
                                np,
                                (rem_pairs - 1) as nat,
                                SpecCoseFields { y: Some(b), ..acc },
                            ),
                        }
                    }
                } else {
                    Err(CborError::UnsupportedAdditionalInfo)
                }
            }
        }
    }
}

pub open spec fn spec_alg_allowed_from(alg: CoseAlg, allowed: Seq<CoseAlg>, idx: nat) -> bool
    decreases allowed.len() - idx,
{
    if idx >= allowed.len() {
        false
    } else if allowed[idx as int] == alg {
        true
    } else {
        spec_alg_allowed_from(alg, allowed, idx + 1)
    }
}

pub open spec fn spec_alg_allowed(alg: CoseAlg, allowed: Seq<CoseAlg>) -> bool {
    spec_alg_allowed_from(alg, allowed, 0)
}

#[inline]
fn cose_alg_eq(a: CoseAlg, b: CoseAlg) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (CoseAlg::Es256, CoseAlg::Es256) => true,
        (CoseAlg::EdDsa, CoseAlg::EdDsa) => true,
        _ => false,
    }
}

fn alg_allowed_at(alg: CoseAlg, allowed: &[CoseAlg], idx: usize) -> (r: bool)
    requires
        idx <= allowed@.len(),
    ensures
        r == spec_alg_allowed_from(alg, allowed@, idx as nat),
    decreases allowed@.len() - idx,
{
    if idx >= allowed.len() {
        false
    } else if cose_alg_eq(allowed[idx], alg) {
        true
    } else {
        alg_allowed_at(alg, allowed, idx + 1)
    }
}

pub fn alg_allowed(alg: CoseAlg, allowed: &[CoseAlg]) -> (r: bool)
    ensures
        r == spec_alg_allowed(alg, allowed@),
{
    alg_allowed_at(alg, allowed, 0)
}

pub open spec fn spec_decode_cose_public_key(
    bytes: Seq<u8>,
    pos: nat,
    allowed_algs: Seq<CoseAlg>,
) -> Result<(SpecCosePublicKey, CoseAlg, nat), CborError> {
    match spec_decode_cbor_head(bytes, pos) {
        Err(e) => Err(e),
        Ok((major, count, body_pos)) => {
            if major != 5u8 {
                Err(CborError::UnexpectedMajorType)
            } else if count > 5u64 {
                Err(CborError::UnsupportedAdditionalInfo)
            } else {
                let init = SpecCoseFields {
                    kty: None,
                    alg: None,
                    crv: None,
                    x: None,
                    y: None,
                };
                match spec_parse_cose_entries(bytes, body_pos, count as nat, init) {
                    Err(e) => Err(e),
                    Ok((f, end_pos)) => match (f.kty, f.alg, f.crv) {
                        (Some(kty), Some(alg), Some(crv)) => {
                            if kty == 2i64 {
                                // EC2 key: must be ES256 (alg = -7) on P-256 (crv = 1) with 32B x and y
                                if alg != -7i64 {
                                    Err(CborError::UnsupportedCoseAlgorithm)
                                } else if crv != 1i64 {
                                    Err(CborError::UnsupportedCoseCurve)
                                } else if !spec_alg_allowed(CoseAlg::Es256, allowed_algs) {
                                    Err(CborError::AlgorithmNotAllowedByPolicy)
                                } else {
                                    match (f.x, f.y) {
                                        (Some(xb), Some(yb)) => {
                                            if xb.len() != 32 || yb.len() != 32 {
                                                Err(CborError::InvalidCoordinateLength)
                                            } else if spec_all_zero_32(xb) || spec_all_zero_32(yb) {
                                                Err(CborError::DegenerateAllZeroCoordinate)
                                            } else {
                                                Ok((SpecCosePublicKey::Es256 { x: xb, y: yb }, CoseAlg::Es256, end_pos))
                                            }
                                        }
                                        _ => Err(CborError::MissingRequiredCoseLabel),
                                    }
                                }
                            } else if kty == 1i64 {
                                // OKP key: must be EdDSA (alg = -8) on Ed25519 (crv = 6) with 32B x and NO y
                                if alg != -8i64 {
                                    Err(CborError::UnsupportedCoseAlgorithm)
                                } else if crv != 6i64 {
                                    Err(CborError::UnsupportedCoseCurve)
                                } else if !spec_alg_allowed(CoseAlg::EdDsa, allowed_algs) {
                                    Err(CborError::AlgorithmNotAllowedByPolicy)
                                } else if f.y.is_some() {
                                    Err(CborError::UnsupportedCoseKeyType)
                                } else {
                                    match f.x {
                                        Some(xb) => {
                                            if xb.len() != 32 {
                                                Err(CborError::InvalidCoordinateLength)
                                            } else if spec_all_zero_32(xb) {
                                                Err(CborError::DegenerateAllZeroCoordinate)
                                            } else {
                                                Ok((SpecCosePublicKey::Ed25519 { x: xb }, CoseAlg::EdDsa, end_pos))
                                            }
                                        }
                                        None => Err(CborError::MissingRequiredCoseLabel),
                                    }
                                }
                            } else {
                                Err(CborError::UnsupportedCoseKeyType)
                            }
                        }
                        _ => Err(CborError::MissingRequiredCoseLabel),
                    },
                }
            }
        }
    }
}

fn vec32_to_array(v: &Vec<u8>) -> (arr: [u8; 32])
    requires
        v@.len() == 32,
    ensures
        arr@ =~= v@,
{
    let mut arr: [u8; 32] = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            v@.len() == 32,
            forall|k: int| 0 <= k < i ==> arr@[k] == v@[k],
        decreases 32 - i,
    {
        arr[i] = v[i];
        i = i + 1;
    }
    arr
}

pub proof fn lemma_cose_entries_bounds(
    bytes: Seq<u8>,
    pos: nat,
    rem_pairs: nat,
    acc: SpecCoseFields,
)
    requires
        pos <= bytes.len(),
    ensures
        match spec_parse_cose_entries(bytes, pos, rem_pairs, acc) {
            Ok((_, end_pos)) => pos <= end_pos <= bytes.len(),
            Err(_) => true,
        },
    decreases rem_pairs,
{
    if rem_pairs > 0 {
        lemma_cbor_head_progress(bytes, pos);
        match spec_decode_cbor_int(bytes, pos) {
            Ok((label, val_pos)) => {
                lemma_cbor_head_progress(bytes, val_pos);
                if label == 1i64 && acc.kty.is_none() {
                    if let Ok((v, np)) = spec_decode_cbor_int(bytes, val_pos) {
                        lemma_cose_entries_bounds(bytes, np, (rem_pairs - 1) as nat, SpecCoseFields { kty: Some(v), ..acc });
                    }
                } else if label == 3i64 && acc.alg.is_none() {
                    if let Ok((v, np)) = spec_decode_cbor_int(bytes, val_pos) {
                        lemma_cose_entries_bounds(bytes, np, (rem_pairs - 1) as nat, SpecCoseFields { alg: Some(v), ..acc });
                    }
                } else if label == -1i64 && acc.crv.is_none() {
                    if let Ok((v, np)) = spec_decode_cbor_int(bytes, val_pos) {
                        lemma_cose_entries_bounds(bytes, np, (rem_pairs - 1) as nat, SpecCoseFields { crv: Some(v), ..acc });
                    }
                } else if label == -2i64 && acc.x.is_none() {
                    if let Ok((b, np)) = spec_decode_cbor_bstr(bytes, val_pos) {
                        lemma_cose_entries_bounds(bytes, np, (rem_pairs - 1) as nat, SpecCoseFields { x: Some(b), ..acc });
                    }
                } else if label == -3i64 && acc.y.is_none() {
                    if let Ok((b, np)) = spec_decode_cbor_bstr(bytes, val_pos) {
                        lemma_cose_entries_bounds(bytes, np, (rem_pairs - 1) as nat, SpecCoseFields { y: Some(b), ..acc });
                    }
                }
            }
            Err(_) => {}
        }
    }
}

struct ExecCoseFields {
    kty: Option<i64>,
    alg: Option<i64>,
    crv: Option<i64>,
    x: Option<Vec<u8>>,
    y: Option<Vec<u8>>,
}

impl ExecCoseFields {
    spec fn view_spec(&self) -> SpecCoseFields {
        SpecCoseFields {
            kty: self.kty,
            alg: self.alg,
            crv: self.crv,
            x: match &self.x { Some(v) => Some(v@), None => None },
            y: match &self.y { Some(v) => Some(v@), None => None },
        }
    }
}

fn parse_cose_entries_exec(
    bytes: &[u8],
    pos: usize,
    rem: usize,
    acc: ExecCoseFields,
) -> (res: Result<(ExecCoseFields, usize), CborError>)
    requires
        pos <= bytes@.len(),
        rem <= 5,
    ensures
        match (res, spec_parse_cose_entries(bytes@, pos as nat, rem as nat, acc.view_spec())) {
            (Ok((f, np)), Ok((sf, snp))) =>
                f.view_spec() == sf && (np as nat) == snp && pos <= np && np <= bytes@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
    decreases rem,
{
    if rem == 0 {
        return Ok((acc, pos));
    }
    let (label, val_pos) = match decode_cbor_int(bytes, pos) {
        Ok(lv) => lv,
        Err(e) => return Err(e),
    };
    if label == 1i64 {
        if acc.kty.is_some() {
            return Err(CborError::DuplicateMapKey);
        }
        let (v, np) = match decode_cbor_int(bytes, val_pos) {
            Ok(vp) => vp,
            Err(e) => return Err(e),
        };
        let next = ExecCoseFields { kty: Some(v), ..acc };
        parse_cose_entries_exec(bytes, np, rem - 1, next)
    } else if label == 3i64 {
        if acc.alg.is_some() {
            return Err(CborError::DuplicateMapKey);
        }
        let (v, np) = match decode_cbor_int(bytes, val_pos) {
            Ok(vp) => vp,
            Err(e) => return Err(e),
        };
        let next = ExecCoseFields { alg: Some(v), ..acc };
        parse_cose_entries_exec(bytes, np, rem - 1, next)
    } else if label == -1i64 {
        if acc.crv.is_some() {
            return Err(CborError::DuplicateMapKey);
        }
        let (v, np) = match decode_cbor_int(bytes, val_pos) {
            Ok(vp) => vp,
            Err(e) => return Err(e),
        };
        let next = ExecCoseFields { crv: Some(v), ..acc };
        parse_cose_entries_exec(bytes, np, rem - 1, next)
    } else if label == -2i64 {
        if acc.x.is_some() {
            return Err(CborError::DuplicateMapKey);
        }
        let (b, np) = match decode_cbor_bstr(bytes, val_pos) {
            Ok(bp) => bp,
            Err(e) => return Err(e),
        };
        let next = ExecCoseFields { x: Some(b), ..acc };
        parse_cose_entries_exec(bytes, np, rem - 1, next)
    } else if label == -3i64 {
        if acc.y.is_some() {
            return Err(CborError::DuplicateMapKey);
        }
        let (b, np) = match decode_cbor_bstr(bytes, val_pos) {
            Ok(bp) => bp,
            Err(e) => return Err(e),
        };
        let next = ExecCoseFields { y: Some(b), ..acc };
        parse_cose_entries_exec(bytes, np, rem - 1, next)
    } else {
        Err(CborError::UnsupportedAdditionalInfo)
    }
}

pub fn decode_cose_public_key(
    bytes: &[u8],
    pos: usize,
    allowed_algs: &[CoseAlg],
) -> (res: Result<(CosePublicKey, CoseAlg, usize), CborError>)
    requires
        pos <= bytes@.len(),
    ensures
        match (res, spec_decode_cose_public_key(bytes@, pos as nat, allowed_algs@)) {
            (Ok((pk, alg, np)), Ok((spk, salg, snp))) =>
                alg == salg
                && (np as nat) == snp
                && pos < np
                && np <= bytes@.len()
                && spec_alg_allowed(alg, allowed_algs@)
                && match (pk, spk) {
                    (CosePublicKey::Es256 { x, y }, SpecCosePublicKey::Es256 { x: sx, y: sy }) =>
                        x@ =~= sx && y@ =~= sy && !spec_all_zero_32(x@) && !spec_all_zero_32(y@),
                    (CosePublicKey::Ed25519 { x }, SpecCosePublicKey::Ed25519 { x: sx }) =>
                        x@ =~= sx && !spec_all_zero_32(x@),
                    _ => false,
                },
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let (major, count, body_pos) = match decode_cbor_head(bytes, pos) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    if major != 5u8 {
        return Err(CborError::UnexpectedMajorType);
    }
    if count > 5u64 {
        return Err(CborError::UnsupportedAdditionalInfo);
    }

    let init_exec = ExecCoseFields {
        kty: None,
        alg: None,
        crv: None,
        x: None,
        y: None,
    };
    let (parsed, cur) = match parse_cose_entries_exec(bytes, body_pos, count as usize, init_exec) {
        Ok(pc) => pc,
        Err(e) => return Err(e),
    };
    let kty = parsed.kty;
    let alg = parsed.alg;
    let crv = parsed.crv;
    let x_opt = parsed.x;
    let y_opt = parsed.y;

    match (kty, alg, crv) {
        (Some(kty_v), Some(alg_v), Some(crv_v)) => {
            if kty_v == 2i64 {
                if alg_v != -7i64 {
                    return Err(CborError::UnsupportedCoseAlgorithm);
                }
                if crv_v != 1i64 {
                    return Err(CborError::UnsupportedCoseCurve);
                }
                if !alg_allowed(CoseAlg::Es256, allowed_algs) {
                    return Err(CborError::AlgorithmNotAllowedByPolicy);
                }
                match (x_opt, y_opt) {
                    (Some(xb), Some(yb)) => {
                        if xb.len() != 32 || yb.len() != 32 {
                            return Err(CborError::InvalidCoordinateLength);
                        }
                        let xa = vec32_to_array(&xb);
                        let ya = vec32_to_array(&yb);
                        if is_all_zero_32(&xa) || is_all_zero_32(&ya) {
                            return Err(CborError::DegenerateAllZeroCoordinate);
                        }
                        Ok((CosePublicKey::Es256 { x: xa, y: ya }, CoseAlg::Es256, cur))
                    }
                    _ => Err(CborError::MissingRequiredCoseLabel),
                }
            } else if kty_v == 1i64 {
                if alg_v != -8i64 {
                    return Err(CborError::UnsupportedCoseAlgorithm);
                }
                if crv_v != 6i64 {
                    return Err(CborError::UnsupportedCoseCurve);
                }
                if !alg_allowed(CoseAlg::EdDsa, allowed_algs) {
                    return Err(CborError::AlgorithmNotAllowedByPolicy);
                }
                if y_opt.is_some() {
                    return Err(CborError::UnsupportedCoseKeyType);
                }
                match x_opt {
                    Some(xb) => {
                        if xb.len() != 32 {
                            return Err(CborError::InvalidCoordinateLength);
                        }
                        let xa = vec32_to_array(&xb);
                        if is_all_zero_32(&xa) {
                            return Err(CborError::DegenerateAllZeroCoordinate);
                        }
                        Ok((CosePublicKey::Ed25519 { x: xa }, CoseAlg::EdDsa, cur))
                    }
                    None => Err(CborError::MissingRequiredCoseLabel),
                }
            } else {
                Err(CborError::UnsupportedCoseKeyType)
            }
        }
        _ => Err(CborError::MissingRequiredCoseLabel),
    }
}

/// Theorem: No `COSE_Key` can ever be accepted unless its algorithm explicitly appears in the
/// Relying Party's `pubKeyCredParams` (`allowed_algs`), blocking `alg: none` and downgrade attacks.
pub proof fn theorem_alg_confusion_rejected(
    bytes: Seq<u8>,
    pos: nat,
    allowed_algs: Seq<CoseAlg>,
)
    ensures
        match spec_decode_cose_public_key(bytes, pos, allowed_algs) {
            Ok((_, alg, _)) => spec_alg_allowed(alg, allowed_algs),
            Err(_) => true,
        },
{
}

} // verus!
