//! W3C WebAuthn Level 3 §5.8.1 `CollectedClientData` JSON Parser & Ceremony Verifier (`vwebauthn::client_data`).
//!
//! Parses UTF-8 `clientDataJSON` bytes into `CollectedClientData` (`type`, `challenge`, `origin`,
//! `crossOrigin`), rejecting:
//! 1. Duplicate security-critical JSON keys (`"type"`, `"challenge"`, `"origin"`, `"crossOrigin"`)
//!    so parser-differential key-shadowing attacks (`{"origin":"https://evil","origin":"https://bank"}`)
//!    are impossible by construction.
//! 2. Ceremony-type confusion (`"webauthn.create"` vs `"webauthn.get"`).
//! 3. Non-canonical or mismatched Base64url challenges.
//! 4. Origin mismatch or unauthorized cross-origin iframe ceremonies (`crossOrigin == true`).

use vstd::prelude::*;
use crate::base64url::{decode_base64url, Base64UrlError};
#[cfg(verus_keep_ghost)]
use crate::base64url::spec_decode_base64url;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CeremonyKind {
    Create,
    Get,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectedClientData {
    pub kind: CeremonyKind,
    pub challenge: Vec<u8>,
    pub origin: Vec<u8>,
    pub cross_origin: bool,
}

pub ghost struct SpecCollectedClientData {
    pub kind: CeremonyKind,
    pub challenge: Seq<u8>,
    pub origin: Seq<u8>,
    pub cross_origin: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClientDataError {
    MalformedJson,
    UnterminatedString,
    InvalidEscapeInString,
    ControlCharInString,
    DuplicateCriticalField,
    MissingType,
    MissingChallenge,
    MissingOrigin,
    UnknownCeremonyType,
    InvalidChallengeBase64Url(Base64UrlError),
    CeremonyTypeMismatch,
    ChallengeMismatch,
    OriginMismatch,
    CrossOriginForbidden,
}

#[inline]
fn ceremony_kind_eq(a: CeremonyKind, b: CeremonyKind) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (CeremonyKind::Create, CeremonyKind::Create) => true,
        (CeremonyKind::Get, CeremonyKind::Get) => true,
        _ => false,
    }
}

pub open spec fn spec_is_json_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8
}

#[inline]
pub fn is_json_ws(b: u8) -> (r: bool)
    ensures
        r == spec_is_json_ws(b),
{
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8
}

pub open spec fn spec_skip_ws(src: Seq<u8>, pos: nat) -> nat
    decreases src.len() - pos,
{
    if pos >= src.len() || !spec_is_json_ws(src[pos as int]) {
        pos
    } else {
        spec_skip_ws(src, pos + 1)
    }
}

pub proof fn lemma_skip_ws_bounds(src: Seq<u8>, pos: nat)
    requires
        pos <= src.len(),
    ensures
        pos <= spec_skip_ws(src, pos) <= src.len(),
    decreases src.len() - pos,
{
    if pos < src.len() && spec_is_json_ws(src[pos as int]) {
        lemma_skip_ws_bounds(src, pos + 1);
    }
}

pub fn skip_ws(src: &[u8], pos: usize) -> (next: usize)
    requires
        pos <= src@.len(),
    ensures
        next as nat == spec_skip_ws(src@, pos as nat),
        pos <= next <= src@.len(),
{
    let n = src.len();
    let mut p = pos;
    while p < n && is_json_ws(src[p])
        invariant
            pos <= p <= n,
            n == src@.len(),
            spec_skip_ws(src@, pos as nat) == spec_skip_ws(src@, p as nat),
        decreases n - p,
    {
        p = p + 1;
    }
    p
}

/// Parse a JSON string body starting just after the opening `"` (`pos` points to first content byte).
/// Supports standard single-character escapes (`\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`);
/// rejects raw control characters (`< 0x20`) and `\u` escapes in security-critical ASCII tokens
/// (`type`, Base64url `challenge`, serialized ASCII `origin`).
pub open spec fn spec_parse_json_string_body(
    src: Seq<u8>,
    pos: nat,
) -> Result<(Seq<u8>, nat), ClientDataError>
    decreases src.len() - pos,
{
    if pos >= src.len() {
        Err(ClientDataError::UnterminatedString)
    } else {
        let b = src[pos as int];
        if b == 0x22u8 {
            Ok((Seq::empty(), pos + 1))
        } else if b == 0x5cu8 {
            if pos + 1 >= src.len() {
                Err(ClientDataError::UnterminatedString)
            } else {
                let esc = src[(pos + 1) as int];
                let decoded: Result<u8, ClientDataError> = if esc == 0x22u8 {
                    Ok(0x22u8)
                } else if esc == 0x5cu8 {
                    Ok(0x5cu8)
                } else if esc == 0x2fu8 {
                    Ok(0x2fu8)
                } else if esc == 0x62u8 {
                    Ok(0x08u8)
                } else if esc == 0x66u8 {
                    Ok(0x0cu8)
                } else if esc == 0x6eu8 {
                    Ok(0x0au8)
                } else if esc == 0x72u8 {
                    Ok(0x0du8)
                } else if esc == 0x74u8 {
                    Ok(0x09u8)
                } else {
                    Err(ClientDataError::InvalidEscapeInString)
                };
                match decoded {
                    Err(e) => Err(e),
                    Ok(ch) => match spec_parse_json_string_body(src, pos + 2) {
                        Err(e) => Err(e),
                        Ok((rest, end_pos)) => Ok((seq![ch] + rest, end_pos)),
                    },
                }
            }
        } else if b < 0x20u8 {
            Err(ClientDataError::ControlCharInString)
        } else {
            match spec_parse_json_string_body(src, pos + 1) {
                Err(e) => Err(e),
                Ok((rest, end_pos)) => Ok((seq![b] + rest, end_pos)),
            }
        }
    }
}

pub proof fn lemma_parse_json_string_body_progress(src: Seq<u8>, pos: nat)
    requires
        pos <= src.len(),
    ensures
        match spec_parse_json_string_body(src, pos) {
            Ok((_, end_pos)) => pos < end_pos && end_pos <= src.len(),
            Err(_) => true,
        },
    decreases src.len() - pos,
{
    if pos < src.len() {
        let b = src[pos as int];
        if b == 0x22u8 {
        } else if b == 0x5cu8 {
            if pos + 1 < src.len() {
                lemma_parse_json_string_body_progress(src, pos + 2);
            }
        } else if b >= 0x20u8 {
            lemma_parse_json_string_body_progress(src, pos + 1);
        }
    }
}

pub fn parse_json_string(src: &[u8], quote_pos: usize) -> (res: Result<(Vec<u8>, usize), ClientDataError>)
    requires
        quote_pos < src@.len(),
        src@[quote_pos as int] == 0x22u8,
    ensures
        match (res, spec_parse_json_string_body(src@, (quote_pos + 1) as nat)) {
            (Ok((v, end_p)), Ok((sv, send_p))) =>
                v@ =~= sv && (end_p as nat) == send_p && quote_pos + 1 < end_p && end_p <= src@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let n = src.len();
    let mut p: usize = quote_pos + 1;
    let mut out: Vec<u8> = Vec::new();
    proof {
        lemma_parse_json_string_body_progress(src@, (quote_pos + 1) as nat);
    }

    while p < n
        invariant
            quote_pos + 1 <= p <= n,
            n == src@.len(),
            spec_parse_json_string_body(src@, (quote_pos + 1) as nat)
                == match spec_parse_json_string_body(src@, p as nat) {
                    Ok((rest, end_p)) => Ok((out@ + rest, end_p)),
                    Err(e) => Err(e),
                },
        decreases n - p,
    {
        let b = src[p];
        if b == 0x22u8 {
            proof {
                assert(out@ + Seq::<u8>::empty() =~= out@);
            }
            return Ok((out, p + 1));
        } else if b == 0x5cu8 {
            if p + 1 >= n {
                return Err(ClientDataError::UnterminatedString);
            }
            let esc = src[p + 1];
            let ch: u8 = if esc == 0x22u8 {
                0x22u8
            } else if esc == 0x5cu8 {
                0x5cu8
            } else if esc == 0x2fu8 {
                0x2fu8
            } else if esc == 0x62u8 {
                0x08u8
            } else if esc == 0x66u8 {
                0x0cu8
            } else if esc == 0x6eu8 {
                0x0au8
            } else if esc == 0x72u8 {
                0x0du8
            } else if esc == 0x74u8 {
                0x09u8
            } else {
                return Err(ClientDataError::InvalidEscapeInString);
            };
            let ghost prev = out@;
            out.push(ch);
            p = p + 2;
            proof {
                assert(out@ =~= prev + seq![ch]);
                match spec_parse_json_string_body(src@, p as nat) {
                    Ok((rest, _)) => {
                        assert(prev + (seq![ch] + rest) =~= (prev + seq![ch]) + rest);
                    }
                    Err(_) => {}
                }
            }
        } else if b < 0x20u8 {
            return Err(ClientDataError::ControlCharInString);
        } else {
            let ghost prev = out@;
            out.push(b);
            p = p + 1;
            proof {
                assert(out@ =~= prev + seq![b]);
                match spec_parse_json_string_body(src@, p as nat) {
                    Ok((rest, _)) => {
                        assert(prev + (seq![b] + rest) =~= (prev + seq![b]) + rest);
                    }
                    Err(_) => {}
                }
            }
        }
    }
    Err(ClientDataError::UnterminatedString)
}

pub open spec fn spec_parse_json_bool(src: Seq<u8>, pos: nat) -> Result<(bool, nat), ClientDataError>
    recommends
        pos <= src.len(),
{
    if pos + 4 <= src.len()
        && src.subrange(pos as int, (pos + 4) as int) =~= seq![0x74u8, 0x72u8, 0x75u8, 0x65u8]
    {
        Ok((true, pos + 4))
    } else if pos + 5 <= src.len()
        && src.subrange(pos as int, (pos + 5) as int) =~= seq![0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8]
    {
        Ok((false, pos + 5))
    } else {
        Err(ClientDataError::MalformedJson)
    }
}

pub fn parse_json_bool(src: &[u8], pos: usize) -> (res: Result<(bool, usize), ClientDataError>)
    requires
        pos <= src@.len(),
    ensures
        match (res, spec_parse_json_bool(src@, pos as nat)) {
            (Ok((b, np)), Ok((sb, snp))) => b == sb && (np as nat) == snp && pos < np && np <= src@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let n = src.len();
    if n - pos >= 4
        && src[pos] == 0x74u8
        && src[pos + 1] == 0x72u8
        && src[pos + 2] == 0x75u8
        && src[pos + 3] == 0x65u8
    {
        proof {
            assert(src@.subrange(pos as int, (pos + 4) as int) =~= seq![0x74u8, 0x72u8, 0x75u8, 0x65u8]);
        }
        return Ok((true, pos + 4));
    }
    if n - pos >= 5
        && src[pos] == 0x66u8
        && src[pos + 1] == 0x61u8
        && src[pos + 2] == 0x6cu8
        && src[pos + 3] == 0x73u8
        && src[pos + 4] == 0x65u8
    {
        proof {
            assert(src@.subrange(pos as int, (pos + 5) as int) =~= seq![0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8]);
        }
        return Ok((false, pos + 5));
    }
    proof {
        if pos + 4 <= src@.len() {
            let s4 = src@.subrange(pos as int, (pos + 4) as int);
            if s4 =~= seq![0x74u8, 0x72u8, 0x75u8, 0x65u8] {
                assert(src@[pos as int] == 0x74u8 && src@[(pos + 1) as int] == 0x72u8
                    && src@[(pos + 2) as int] == 0x75u8 && src@[(pos + 3) as int] == 0x65u8);
            }
        }
        if pos + 5 <= src@.len() {
            let s5 = src@.subrange(pos as int, (pos + 5) as int);
            if s5 =~= seq![0x66u8, 0x61u8, 0x6cu8, 0x73u8, 0x65u8] {
                assert(src@[pos as int] == 0x66u8 && src@[(pos + 1) as int] == 0x61u8
                    && src@[(pos + 2) as int] == 0x6cu8 && src@[(pos + 3) as int] == 0x73u8
                    && src@[(pos + 4) as int] == 0x65u8);
            }
        }
    }
    Err(ClientDataError::MalformedJson)
}

pub open spec fn spec_key_type() -> Seq<u8> {
    seq![0x74u8, 0x79u8, 0x70u8, 0x65u8] // "type"
}

pub open spec fn spec_key_challenge() -> Seq<u8> {
    seq![0x63u8, 0x68u8, 0x61u8, 0x6cu8, 0x6cu8, 0x65u8, 0x6eu8, 0x67u8, 0x65u8] // "challenge"
}

pub open spec fn spec_key_origin() -> Seq<u8> {
    seq![0x6fu8, 0x72u8, 0x69u8, 0x67u8, 0x69u8, 0x6eu8] // "origin"
}

pub open spec fn spec_key_cross_origin() -> Seq<u8> {
    seq![0x63u8, 0x72u8, 0x6fu8, 0x73u8, 0x73u8, 0x4fu8, 0x72u8, 0x69u8, 0x67u8, 0x69u8, 0x6eu8] // "crossOrigin"
}

pub open spec fn spec_val_webauthn_create() -> Seq<u8> {
    seq![0x77u8, 0x65u8, 0x62u8, 0x61u8, 0x75u8, 0x74u8, 0x68u8, 0x6eu8, 0x2eu8, 0x63u8, 0x72u8, 0x65u8, 0x61u8, 0x74u8, 0x65u8]
}

pub open spec fn spec_val_webauthn_get() -> Seq<u8> {
    seq![0x77u8, 0x65u8, 0x62u8, 0x61u8, 0x75u8, 0x74u8, 0x68u8, 0x6eu8, 0x2eu8, 0x67u8, 0x65u8, 0x74u8]
}

fn slice_eq_lit(s: &[u8], lit: &[u8]) -> (r: bool)
    ensures
        r == (s@ =~= lit@),
{
    if s.len() != lit.len() {
        return false;
    }
    let n = s.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == s@.len(),
            n == lit@.len(),
            forall|k: int| 0 <= k < i ==> s@[k] == lit@[k],
        decreases n - i,
    {
        if s[i] != lit[i] {
            proof {
                assert(!(s@ =~= lit@));
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(s@ =~= lit@);
    }
    true
}

pub ghost struct SpecClientFields {
    pub ty: Option<Seq<u8>>,
    pub challenge_b64: Option<Seq<u8>>,
    pub origin: Option<Seq<u8>>,
    pub cross_origin: Option<bool>,
}

/// Parse one `"key": value` member starting at `pos` (`pos <= src.len()`).
/// Returns `Ok((updated_fields, next_pos_or_end, has_more_members))`.
pub open spec fn spec_parse_one_member(
    src: Seq<u8>,
    pos: nat,
    acc: SpecClientFields,
) -> Result<(SpecClientFields, nat, bool), ClientDataError> {
    let p_key = spec_skip_ws(src, pos);
    if p_key >= src.len() || src[p_key as int] != 0x22u8 {
        Err(ClientDataError::MalformedJson)
    } else {
        match spec_parse_json_string_body(src, p_key + 1) {
            Err(e) => Err(e),
            Ok((key, after_key)) => {
                let p_colon = spec_skip_ws(src, after_key);
                if p_colon >= src.len() || src[p_colon as int] != 0x3au8 {
                    Err(ClientDataError::MalformedJson)
                } else {
                    let p_val = spec_skip_ws(src, p_colon + 1);
                    if p_val >= src.len() {
                        Err(ClientDataError::MalformedJson)
                    } else if key =~= spec_key_cross_origin() {
                        if acc.cross_origin.is_some() {
                            Err(ClientDataError::DuplicateCriticalField)
                        } else {
                            match spec_parse_json_bool(src, p_val) {
                                Err(e) => Err(e),
                                Ok((bval, after_val)) => {
                                    let next_acc = SpecClientFields {
                                        cross_origin: Some(bval),
                                        ..acc
                                    };
                                    let p_sep = spec_skip_ws(src, after_val);
                                    if p_sep >= src.len() {
                                        Err(ClientDataError::MalformedJson)
                                    } else if src[p_sep as int] == 0x2cu8 {
                                        Ok((next_acc, p_sep + 1, true))
                                    } else if src[p_sep as int] == 0x7du8 {
                                        Ok((next_acc, p_sep + 1, false))
                                    } else {
                                        Err(ClientDataError::MalformedJson)
                                    }
                                }
                            }
                        }
                    } else if src[p_val as int] == 0x22u8 {
                        match spec_parse_json_string_body(src, p_val + 1) {
                            Err(e) => Err(e),
                            Ok((sval, after_val)) => {
                                let updated: Result<SpecClientFields, ClientDataError> =
                                    if key =~= spec_key_type() {
                                        if acc.ty.is_some() {
                                            Err(ClientDataError::DuplicateCriticalField)
                                        } else {
                                            Ok(SpecClientFields { ty: Some(sval), ..acc })
                                        }
                                    } else if key =~= spec_key_challenge() {
                                        if acc.challenge_b64.is_some() {
                                            Err(ClientDataError::DuplicateCriticalField)
                                        } else {
                                            Ok(SpecClientFields { challenge_b64: Some(sval), ..acc })
                                        }
                                    } else if key =~= spec_key_origin() {
                                        if acc.origin.is_some() {
                                            Err(ClientDataError::DuplicateCriticalField)
                                        } else {
                                            Ok(SpecClientFields { origin: Some(sval), ..acc })
                                        }
                                    } else {
                                        Ok(acc)
                                    };
                                match updated {
                                    Err(e) => Err(e),
                                    Ok(next_acc) => {
                                        let p_sep = spec_skip_ws(src, after_val);
                                        if p_sep >= src.len() {
                                            Err(ClientDataError::MalformedJson)
                                        } else if src[p_sep as int] == 0x2cu8 {
                                            Ok((next_acc, p_sep + 1, true))
                                        } else if src[p_sep as int] == 0x7du8 {
                                            Ok((next_acc, p_sep + 1, false))
                                        } else {
                                            Err(ClientDataError::MalformedJson)
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        match spec_parse_json_bool(src, p_val) {
                            Err(e) => Err(e),
                            Ok((_ignored, after_val)) => {
                                let p_sep = spec_skip_ws(src, after_val);
                                if p_sep >= src.len() {
                                    Err(ClientDataError::MalformedJson)
                                } else if src[p_sep as int] == 0x2cu8 {
                                    Ok((acc, p_sep + 1, true))
                                } else if src[p_sep as int] == 0x7du8 {
                                    Ok((acc, p_sep + 1, false))
                                } else {
                                    Err(ClientDataError::MalformedJson)
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

pub proof fn lemma_parse_one_member_progress(
    src: Seq<u8>,
    pos: nat,
    acc: SpecClientFields,
)
    requires
        pos <= src.len(),
    ensures
        match spec_parse_one_member(src, pos, acc) {
            Ok((_, next_pos, _)) => pos < next_pos && next_pos <= src.len(),
            Err(_) => true,
        },
{
    lemma_skip_ws_bounds(src, pos);
    let p_key = spec_skip_ws(src, pos);
    if p_key < src.len() && src[p_key as int] == 0x22u8 {
        lemma_parse_json_string_body_progress(src, p_key + 1);
        if let Ok((_, after_key)) = spec_parse_json_string_body(src, p_key + 1) {
            lemma_skip_ws_bounds(src, after_key);
            let p_colon = spec_skip_ws(src, after_key);
            if p_colon < src.len() && src[p_colon as int] == 0x3au8 {
                lemma_skip_ws_bounds(src, p_colon + 1);
                let p_val = spec_skip_ws(src, p_colon + 1);
                if p_val < src.len() {
                    if src[p_val as int] == 0x22u8 {
                        lemma_parse_json_string_body_progress(src, p_val + 1);
                        if let Ok((_, after_val)) = spec_parse_json_string_body(src, p_val + 1) {
                            lemma_skip_ws_bounds(src, after_val);
                        }
                    }
                    if let Ok((_, after_bval)) = spec_parse_json_bool(src, p_val) {
                        lemma_skip_ws_bounds(src, after_bval);
                    }
                }
            }
        }
    }
}

pub open spec fn spec_parse_members(
    src: Seq<u8>,
    pos: nat,
    acc: SpecClientFields,
) -> Result<(SpecClientFields, nat), ClientDataError>
    decreases src.len() - pos,
{
    if pos >= src.len() {
        Err(ClientDataError::MalformedJson)
    } else {
        match spec_parse_one_member(src, pos, acc) {
            Err(e) => Err(e),
            Ok((next_acc, next_pos, has_more)) => {
                if next_pos <= pos || next_pos > src.len() {
                    Err(ClientDataError::MalformedJson)
                } else if has_more {
                    spec_parse_members(src, next_pos, next_acc)
                } else {
                    Ok((next_acc, next_pos))
                }
            }
        }
    }
}

pub open spec fn spec_parse_client_data_json(
    raw: Seq<u8>,
) -> Result<SpecCollectedClientData, ClientDataError> {
    let p0 = spec_skip_ws(raw, 0);
    if p0 >= raw.len() || raw[p0 as int] != 0x7bu8 {
        Err(ClientDataError::MalformedJson)
    } else {
        let init = SpecClientFields {
            ty: None,
            challenge_b64: None,
            origin: None,
            cross_origin: None,
        };
        match spec_parse_members(raw, p0 + 1, init) {
            Err(e) => Err(e),
            Ok((fields, after_obj)) => {
                let pend = spec_skip_ws(raw, after_obj);
                if pend != raw.len() {
                    Err(ClientDataError::MalformedJson)
                } else {
                    match fields.ty {
                        None => Err(ClientDataError::MissingType),
                        Some(ty_bytes) => {
                            let kind_res: Result<CeremonyKind, ClientDataError> =
                                if ty_bytes =~= spec_val_webauthn_create() {
                                    Ok(CeremonyKind::Create)
                                } else if ty_bytes =~= spec_val_webauthn_get() {
                                    Ok(CeremonyKind::Get)
                                } else {
                                    Err(ClientDataError::UnknownCeremonyType)
                                };
                            match kind_res {
                                Err(e) => Err(e),
                                Ok(kind) => match fields.challenge_b64 {
                                    None => Err(ClientDataError::MissingChallenge),
                                    Some(ch_b64) => match spec_decode_base64url(ch_b64) {
                                        Err(be) => Err(ClientDataError::InvalidChallengeBase64Url(be)),
                                        Ok(challenge) => match fields.origin {
                                            None => Err(ClientDataError::MissingOrigin),
                                            Some(origin) => Ok(SpecCollectedClientData {
                                                kind,
                                                challenge,
                                                origin,
                                                cross_origin: match fields.cross_origin {
                                                    Some(b) => b,
                                                    None => false,
                                                },
                                            }),
                                        },
                                    },
                                },
                            }
                        }
                    }
                }
            }
        }
    }
}

struct ExecClientFields {
    ty: Option<Vec<u8>>,
    challenge_b64: Option<Vec<u8>>,
    origin: Option<Vec<u8>>,
    cross_origin: Option<bool>,
}

impl ExecClientFields {
    spec fn view_spec(&self) -> SpecClientFields {
        SpecClientFields {
            ty: match &self.ty { Some(v) => Some(v@), None => None },
            challenge_b64: match &self.challenge_b64 { Some(v) => Some(v@), None => None },
            origin: match &self.origin { Some(v) => Some(v@), None => None },
            cross_origin: self.cross_origin,
        }
    }
}

fn parse_one_member_exec(
    raw: &[u8],
    pos: usize,
    acc: ExecClientFields,
) -> (res: Result<(ExecClientFields, usize, bool), ClientDataError>)
    requires
        pos <= raw@.len(),
    ensures
        match (res, spec_parse_one_member(raw@, pos as nat, acc.view_spec())) {
            (Ok((f, np, more)), Ok((sf, snp, smore))) =>
                f.view_spec() == sf
                && (np as nat) == snp
                && more == smore
                && pos < np
                && np <= raw@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    proof {
        lemma_parse_one_member_progress(raw@, pos as nat, acc.view_spec());
    }
    let n = raw.len();
    let p_key = skip_ws(raw, pos);
    if p_key >= n || raw[p_key] != 0x22u8 {
        return Err(ClientDataError::MalformedJson);
    }
    let (key, after_key) = match parse_json_string(raw, p_key) {
        Ok(kv) => kv,
        Err(e) => return Err(e),
    };
    let p_colon = skip_ws(raw, after_key);
    if p_colon >= n || raw[p_colon] != 0x3au8 {
        return Err(ClientDataError::MalformedJson);
    }
    let p_val = skip_ws(raw, p_colon + 1);
    if p_val >= n {
        return Err(ClientDataError::MalformedJson);
    }

    let is_cross = slice_eq_lit(&key, &[0x63, 0x72, 0x6f, 0x73, 0x73, 0x4f, 0x72, 0x69, 0x67, 0x69, 0x6e]);
    proof {
        assert(seq![0x63u8, 0x72u8, 0x6fu8, 0x73u8, 0x73u8, 0x4fu8, 0x72u8, 0x69u8, 0x67u8, 0x69u8, 0x6eu8]
            =~= spec_key_cross_origin());
    }

    let mut next_acc = acc;
    let after_val: usize;
    if is_cross {
        if next_acc.cross_origin.is_some() {
            return Err(ClientDataError::DuplicateCriticalField);
        }
        let (bval, av) = match parse_json_bool(raw, p_val) {
            Ok(bv) => bv,
            Err(e) => return Err(e),
        };
        next_acc.cross_origin = Some(bval);
        after_val = av;
    } else if raw[p_val] == 0x22u8 {
        let (sval, av) = match parse_json_string(raw, p_val) {
            Ok(sv) => sv,
            Err(e) => return Err(e),
        };
        let is_ty = slice_eq_lit(&key, &[0x74, 0x79, 0x70, 0x65]);
        let is_ch = slice_eq_lit(&key, &[0x63, 0x68, 0x61, 0x6c, 0x6c, 0x65, 0x6e, 0x67, 0x65]);
        let is_orig = slice_eq_lit(&key, &[0x6f, 0x72, 0x69, 0x67, 0x69, 0x6e]);
        proof {
            assert(seq![0x74u8, 0x79u8, 0x70u8, 0x65u8] =~= spec_key_type());
            assert(seq![0x63u8, 0x68u8, 0x61u8, 0x6cu8, 0x6cu8, 0x65u8, 0x6eu8, 0x67u8, 0x65u8] =~= spec_key_challenge());
            assert(seq![0x6fu8, 0x72u8, 0x69u8, 0x67u8, 0x69u8, 0x6eu8] =~= spec_key_origin());
        }
        if is_ty {
            if next_acc.ty.is_some() {
                return Err(ClientDataError::DuplicateCriticalField);
            }
            next_acc.ty = Some(sval);
        } else if is_ch {
            if next_acc.challenge_b64.is_some() {
                return Err(ClientDataError::DuplicateCriticalField);
            }
            next_acc.challenge_b64 = Some(sval);
        } else if is_orig {
            if next_acc.origin.is_some() {
                return Err(ClientDataError::DuplicateCriticalField);
            }
            next_acc.origin = Some(sval);
        }
        after_val = av;
    } else {
        let (_ignored, av) = match parse_json_bool(raw, p_val) {
            Ok(bv) => bv,
            Err(e) => return Err(e),
        };
        after_val = av;
    }

    let p_sep = skip_ws(raw, after_val);
    if p_sep >= n {
        return Err(ClientDataError::MalformedJson);
    }
    if raw[p_sep] == 0x2cu8 {
        Ok((next_acc, p_sep + 1, true))
    } else if raw[p_sep] == 0x7du8 {
        Ok((next_acc, p_sep + 1, false))
    } else {
        Err(ClientDataError::MalformedJson)
    }
}

fn parse_members_exec(
    raw: &[u8],
    pos: usize,
    acc: ExecClientFields,
) -> (res: Result<(ExecClientFields, usize), ClientDataError>)
    requires
        pos <= raw@.len(),
    ensures
        match (res, spec_parse_members(raw@, pos as nat, acc.view_spec())) {
            (Ok((f, np)), Ok((sf, snp))) =>
                f.view_spec() == sf && (np as nat) == snp && np <= raw@.len(),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
    decreases raw@.len() - pos,
{
    if pos >= raw.len() {
        return Err(ClientDataError::MalformedJson);
    }
    let (next_acc, next_pos, has_more) = match parse_one_member_exec(raw, pos, acc) {
        Ok(m) => m,
        Err(e) => return Err(e),
    };
    if has_more {
        parse_members_exec(raw, next_pos, next_acc)
    } else {
        Ok((next_acc, next_pos))
    }
}

pub fn parse_client_data_json(raw: &[u8]) -> (res: Result<CollectedClientData, ClientDataError>)
    ensures
        match (res, spec_parse_client_data_json(raw@)) {
            (Ok(cd), Ok(scd)) =>
                cd.kind == scd.kind
                && cd.challenge@ =~= scd.challenge
                && cd.origin@ =~= scd.origin
                && cd.cross_origin == scd.cross_origin,
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let n = raw.len();
    let p0 = skip_ws(raw, 0);
    if p0 >= n || raw[p0] != 0x7bu8 {
        return Err(ClientDataError::MalformedJson);
    }
    let init_exec = ExecClientFields {
        ty: None,
        challenge_b64: None,
        origin: None,
        cross_origin: None,
    };
    let (fields, after_obj) = match parse_members_exec(raw, p0 + 1, init_exec) {
        Ok(fa) => fa,
        Err(e) => return Err(e),
    };
    let pend = skip_ws(raw, after_obj);
    if pend != n {
        return Err(ClientDataError::MalformedJson);
    }
    let ty_bytes = match fields.ty {
        Some(v) => v,
        None => return Err(ClientDataError::MissingType),
    };
    let is_create = slice_eq_lit(
        &ty_bytes,
        &[0x77, 0x65, 0x62, 0x61, 0x75, 0x74, 0x68, 0x6e, 0x2e, 0x63, 0x72, 0x65, 0x61, 0x74, 0x65],
    );
    let is_get = slice_eq_lit(
        &ty_bytes,
        &[0x77, 0x65, 0x62, 0x61, 0x75, 0x74, 0x68, 0x6e, 0x2e, 0x67, 0x65, 0x74],
    );
    proof {
        assert(seq![0x77u8, 0x65u8, 0x62u8, 0x61u8, 0x75u8, 0x74u8, 0x68u8, 0x6eu8, 0x2eu8, 0x63u8, 0x72u8, 0x65u8, 0x61u8, 0x74u8, 0x65u8]
            =~= spec_val_webauthn_create());
        assert(seq![0x77u8, 0x65u8, 0x62u8, 0x61u8, 0x75u8, 0x74u8, 0x68u8, 0x6eu8, 0x2eu8, 0x67u8, 0x65u8, 0x74u8]
            =~= spec_val_webauthn_get());
    }
    let kind = if is_create {
        CeremonyKind::Create
    } else if is_get {
        CeremonyKind::Get
    } else {
        return Err(ClientDataError::UnknownCeremonyType);
    };
    let ch_b64 = match fields.challenge_b64 {
        Some(v) => v,
        None => return Err(ClientDataError::MissingChallenge),
    };
    let challenge = match decode_base64url(&ch_b64) {
        Ok(c) => c,
        Err(be) => return Err(ClientDataError::InvalidChallengeBase64Url(be)),
    };
    let origin = match fields.origin {
        Some(v) => v,
        None => return Err(ClientDataError::MissingOrigin),
    };
    let cross_origin = match fields.cross_origin {
        Some(b) => b,
        None => false,
    };
    Ok(CollectedClientData {
        kind,
        challenge,
        origin,
        cross_origin,
    })
}

pub open spec fn spec_verify_client_data(
    raw: Seq<u8>,
    expected_kind: CeremonyKind,
    expected_challenge: Seq<u8>,
    expected_origin: Seq<u8>,
    allow_cross_origin: bool,
) -> Result<SpecCollectedClientData, ClientDataError> {
    match spec_parse_client_data_json(raw) {
        Err(e) => Err(e),
        Ok(cd) => {
            if cd.kind != expected_kind {
                Err(ClientDataError::CeremonyTypeMismatch)
            } else if !(cd.challenge =~= expected_challenge) {
                Err(ClientDataError::ChallengeMismatch)
            } else if !(cd.origin =~= expected_origin) {
                Err(ClientDataError::OriginMismatch)
            } else if cd.cross_origin && !allow_cross_origin {
                Err(ClientDataError::CrossOriginForbidden)
            } else {
                Ok(cd)
            }
        }
    }
}

pub fn verify_client_data(
    raw: &[u8],
    expected_kind: CeremonyKind,
    expected_challenge: &[u8],
    expected_origin: &[u8],
    allow_cross_origin: bool,
) -> (res: Result<CollectedClientData, ClientDataError>)
    ensures
        match (
            res,
            spec_verify_client_data(
                raw@,
                expected_kind,
                expected_challenge@,
                expected_origin@,
                allow_cross_origin,
            ),
        ) {
            (Ok(cd), Ok(scd)) =>
                cd.kind == scd.kind
                && cd.challenge@ =~= scd.challenge
                && cd.origin@ =~= scd.origin
                && cd.cross_origin == scd.cross_origin,
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let cd = match parse_client_data_json(raw) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    if !ceremony_kind_eq(cd.kind, expected_kind) {
        return Err(ClientDataError::CeremonyTypeMismatch);
    }
    let ok_ch = slice_eq_lit(&cd.challenge, expected_challenge);
    if !ok_ch {
        return Err(ClientDataError::ChallengeMismatch);
    }
    let ok_orig = slice_eq_lit(&cd.origin, expected_origin);
    if !ok_orig {
        return Err(ClientDataError::OriginMismatch);
    }
    if cd.cross_origin && !allow_cross_origin {
        return Err(ClientDataError::CrossOriginForbidden);
    }
    Ok(cd)
}

/// Theorem: Registration assertions (`"webauthn.create"`) can never pass an authentication
/// ceremony (`expected_kind == CeremonyKind::Get`), and any challenge or origin mismatch fails.
pub proof fn theorem_ceremony_rejects_wrong_type_challenge_or_origin(
    raw: Seq<u8>,
    expected_kind: CeremonyKind,
    expected_challenge: Seq<u8>,
    expected_origin: Seq<u8>,
    allow_cross_origin: bool,
)
    ensures
        match spec_verify_client_data(raw, expected_kind, expected_challenge, expected_origin, allow_cross_origin) {
            Ok(cd) =>
                cd.kind == expected_kind
                && cd.challenge =~= expected_challenge
                && cd.origin =~= expected_origin
                && (!cd.cross_origin || allow_cross_origin),
            Err(_) => true,
        },
{
}

} // verus!
