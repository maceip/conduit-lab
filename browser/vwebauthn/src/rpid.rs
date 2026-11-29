//! W3C WebAuthn Level 3 §5.1.3 / §13.4.3 Effective Domain & Relying Party ID Policy (`vwebauthn::rpid`).
//!
//! Enforces and proves:
//! 1. Secure-context origin requirement (`https://<domain>` or `http://localhost` loopback; opaque
//!    origins and plaintext remote HTTP origins are unconditionally rejected).
//! 2. Canonical DNS host syntax (`a-z`, `0-9`, `-`, `.`; non-empty labels; no leading/trailing `.` or `-`).
//! 3. Registrable-domain suffix boundary (`origin.host == rp_id` OR `origin.host == sub + "." + rp_id`),
//!    ruling out dotless suffix-confusion attacks (`evilexample.com` vs `example.com`).
//! 4. Public-suffix floor (`label_count(rp_id) >= min_registrable_labels` unless `localhost`),
//!    ruling out TLD-wide supercookie / cross-tenant credential registration (`rpId = "com"` or `"co.uk"`).

use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OriginScheme {
    Https,
    Http,
    OpaqueOrOther,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WebOrigin {
    pub scheme: OriginScheme,
    pub host: Vec<u8>,
    pub port: Option<u16>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RpIdError {
    InsecureOriginScheme,
    InvalidOriginHostSyntax,
    InvalidRpIdSyntax,
    PublicSuffixForbidden,
    RpIdNotRegistrableSuffixOfOrigin,
}

pub open spec fn spec_is_label_char(b: u8) -> bool {
    (0x61u8 <= b && b <= 0x7au8) || (0x30u8 <= b && b <= 0x39u8) || b == 0x2du8
}

#[inline]
pub fn is_label_char(b: u8) -> (r: bool)
    ensures
        r == spec_is_label_char(b),
{
    (0x61u8 <= b && b <= 0x7au8) || (0x30u8 <= b && b <= 0x39u8) || b == 0x2du8
}

pub open spec fn spec_is_localhost(h: Seq<u8>) -> bool {
    h =~= seq![0x6cu8, 0x6fu8, 0x63u8, 0x61u8, 0x6cu8, 0x68u8, 0x6fu8, 0x73u8, 0x74u8]
}

pub fn is_localhost(h: &[u8]) -> (r: bool)
    ensures
        r == spec_is_localhost(h@),
{
    if h.len() != 9 {
        return false;
    }
    let ok = h[0] == 0x6cu8
        && h[1] == 0x6fu8
        && h[2] == 0x63u8
        && h[3] == 0x61u8
        && h[4] == 0x6cu8
        && h[5] == 0x68u8
        && h[6] == 0x6fu8
        && h[7] == 0x73u8
        && h[8] == 0x74u8;
    proof {
        if ok {
            assert(h@ =~= seq![0x6cu8, 0x6fu8, 0x63u8, 0x61u8, 0x6cu8, 0x68u8, 0x6fu8, 0x73u8, 0x74u8]);
        }
    }
    ok
}

pub open spec fn spec_valid_domain_inner(d: Seq<u8>, idx: nat) -> bool
    recommends
        idx <= d.len(),
    decreases d.len() - idx,
{
    if idx >= d.len() {
        true
    } else {
        let b = d[idx as int];
        let char_ok = if b == 0x2eu8 {
            idx > 0
                && idx + 1 < d.len()
                && d[(idx - 1) as int] != 0x2eu8
                && d[(idx - 1) as int] != 0x2du8
                && d[(idx + 1) as int] != 0x2du8
        } else {
            spec_is_label_char(b)
        };
        char_ok && spec_valid_domain_inner(d, idx + 1)
    }
}

pub open spec fn spec_valid_domain_syntax(d: Seq<u8>) -> bool {
    1 <= d.len() <= 253
        && d[0] != 0x2eu8
        && d[0] != 0x2du8
        && d[(d.len() - 1) as int] != 0x2eu8
        && d[(d.len() - 1) as int] != 0x2du8
        && spec_valid_domain_inner(d, 0)
}

pub fn valid_domain_syntax(d: &[u8]) -> (r: bool)
    ensures
        r == spec_valid_domain_syntax(d@),
{
    let n = d.len();
    if n < 1 || n > 253 {
        return false;
    }
    if d[0] == 0x2eu8 || d[0] == 0x2du8 || d[n - 1] == 0x2eu8 || d[n - 1] == 0x2du8 {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == d@.len(),
            1 <= n <= 253,
            spec_valid_domain_inner(d@, 0) == spec_valid_domain_inner(d@, i as nat),
        decreases n - i,
    {
        let b = d[i];
        let ok = if b == 0x2eu8 {
            i > 0
                && i + 1 < n
                && d[i - 1] != 0x2eu8
                && d[i - 1] != 0x2du8
                && d[i + 1] != 0x2du8
        } else {
            is_label_char(b)
        };
        if !ok {
            proof {
                assert(!spec_valid_domain_inner(d@, i as nat));
            }
            return false;
        }
        i = i + 1;
    }
    true
}

pub open spec fn spec_count_dots(d: Seq<u8>, idx: nat) -> nat
    recommends
        idx <= d.len(),
    decreases d.len() - idx,
{
    if idx >= d.len() {
        0
    } else {
        let here: nat = if d[idx as int] == 0x2eu8 { 1 } else { 0 };
        here + spec_count_dots(d, idx + 1)
    }
}

pub open spec fn spec_label_count(d: Seq<u8>) -> nat {
    1 + spec_count_dots(d, 0)
}

pub fn label_count(d: &[u8]) -> (c: usize)
    requires
        d@.len() <= 253,
    ensures
        c as nat == spec_label_count(d@),
{
    let n = d.len();
    let mut dots: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == d@.len(),
            n <= 253,
            dots <= i,
            (dots as nat) + spec_count_dots(d@, i as nat) == spec_count_dots(d@, 0),
        decreases n - i,
    {
        if d[i] == 0x2eu8 {
            dots = dots + 1;
        }
        i = i + 1;
    }
    1 + dots
}

pub open spec fn spec_is_registrable_domain_suffix(origin_host: Seq<u8>, rp_id: Seq<u8>) -> bool {
    if origin_host =~= rp_id {
        true
    } else if origin_host.len() > rp_id.len() + 1 {
        let split = (origin_host.len() - rp_id.len()) as int;
        origin_host[split - 1] == 0x2eu8
            && origin_host.subrange(split, origin_host.len() as int) =~= rp_id
    } else {
        false
    }
}

pub fn is_registrable_domain_suffix(origin_host: &[u8], rp_id: &[u8]) -> (r: bool)
    ensures
        r == spec_is_registrable_domain_suffix(origin_host@, rp_id@),
{
    let oh_len = origin_host.len();
    let rp_len = rp_id.len();
    if oh_len == rp_len {
        let mut idx: usize = 0;
        while idx < oh_len
            invariant
                0 <= idx <= oh_len,
                oh_len == origin_host@.len(),
                rp_len == rp_id@.len(),
                oh_len == rp_len,
                forall|k: int| 0 <= k < idx ==> origin_host@[k] == rp_id@[k],
            decreases oh_len - idx,
        {
            if origin_host[idx] != rp_id[idx] {
                proof {
                    assert(!(origin_host@ =~= rp_id@));
                }
                return false;
            }
            idx = idx + 1;
        }
        proof {
            assert(origin_host@ =~= rp_id@);
        }
        return true;
    }
    if oh_len <= rp_len || oh_len - rp_len <= 1 {
        return false;
    }
    let split: usize = oh_len - rp_len;
    if origin_host[split - 1] != 0x2eu8 {
        return false;
    }
    let mut j: usize = 0;
    while j < rp_len
        invariant
            0 <= j <= rp_len,
            oh_len == origin_host@.len(),
            rp_len == rp_id@.len(),
            split == oh_len - rp_len,
            split > 1,
            origin_host@[(split - 1) as int] == 0x2eu8,
            forall|k: int| 0 <= k < j ==> origin_host@[(split as int) + k] == rp_id@[k],
        decreases rp_len - j,
    {
        if origin_host[split + j] != rp_id[j] {
            proof {
                let tail = origin_host@.subrange(split as int, oh_len as int);
                assert(tail[j as int] != rp_id@[j as int]);
                assert(!(tail =~= rp_id@));
            }
            return false;
        }
        j = j + 1;
    }
    proof {
        assert(origin_host@.subrange(split as int, oh_len as int) =~= rp_id@);
    }
    true
}

pub open spec fn spec_is_secure_webauthn_origin(scheme: OriginScheme, host: Seq<u8>) -> bool {
    match scheme {
        OriginScheme::Https => true,
        OriginScheme::Http => spec_is_localhost(host),
        OriginScheme::OpaqueOrOther => false,
    }
}

/// Pure mathematical specification of W3C WebAuthn Level 3 §5.1.3 RP ID resolution and validation.
/// `min_registrable_labels` is the eTLD+1 label floor for `origin.host` (typically `2` for
/// standard TLDs like `.com`, or `3` for multipart public suffixes like `.co.uk` / `.github.io`).
pub open spec fn spec_validate_rp_id(
    scheme: OriginScheme,
    origin_host: Seq<u8>,
    requested_rp_id: Option<Seq<u8>>,
    min_registrable_labels: nat,
) -> Result<Seq<u8>, RpIdError> {
    if !spec_valid_domain_syntax(origin_host) {
        Err(RpIdError::InvalidOriginHostSyntax)
    } else if !spec_is_secure_webauthn_origin(scheme, origin_host) {
        Err(RpIdError::InsecureOriginScheme)
    } else {
        let effective = match requested_rp_id {
            Some(rp) => rp,
            None => origin_host,
        };
        if !spec_valid_domain_syntax(effective) {
            Err(RpIdError::InvalidRpIdSyntax)
        } else if !spec_is_localhost(effective) && spec_label_count(effective) < min_registrable_labels {
            Err(RpIdError::PublicSuffixForbidden)
        } else if !spec_is_registrable_domain_suffix(origin_host, effective) {
            Err(RpIdError::RpIdNotRegistrableSuffixOfOrigin)
        } else {
            Ok(effective)
        }
    }
}

pub fn validate_rp_id(
    origin: &WebOrigin,
    requested_rp_id: Option<&[u8]>,
    min_registrable_labels: usize,
) -> (res: Result<Vec<u8>, RpIdError>)
    ensures
        match (
            res,
            spec_validate_rp_id(
                origin.scheme,
                origin.host@,
                match requested_rp_id {
                    Some(s) => Some(s@),
                    None => None,
                },
                min_registrable_labels as nat,
            ),
        ) {
            (Ok(eff), Ok(seff)) => eff@ =~= seff && eff@.len() <= 253,
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    if !valid_domain_syntax(&origin.host) {
        return Err(RpIdError::InvalidOriginHostSyntax);
    }
    let secure = match origin.scheme {
        OriginScheme::Https => true,
        OriginScheme::Http => is_localhost(&origin.host),
        OriginScheme::OpaqueOrOther => false,
    };
    if !secure {
        return Err(RpIdError::InsecureOriginScheme);
    }

    let eff_slice: &[u8] = match requested_rp_id {
        Some(s) => s,
        None => &origin.host,
    };
    if !valid_domain_syntax(eff_slice) {
        return Err(RpIdError::InvalidRpIdSyntax);
    }
    if !is_localhost(eff_slice) && label_count(eff_slice) < min_registrable_labels {
        return Err(RpIdError::PublicSuffixForbidden);
    }
    if !is_registrable_domain_suffix(&origin.host, eff_slice) {
        return Err(RpIdError::RpIdNotRegistrableSuffixOfOrigin);
    }

    let mut out: Vec<u8> = Vec::with_capacity(eff_slice.len());
    let mut k: usize = 0;
    while k < eff_slice.len()
        invariant
            0 <= k <= eff_slice@.len(),
            out@.len() == k,
            forall|i: int| 0 <= i < k ==> out@[i] == eff_slice@[i],
        decreases eff_slice@.len() - k,
    {
        out.push(eff_slice[k]);
        k = k + 1;
    }
    proof {
        assert(out@ =~= eff_slice@);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Machine-Checked RP ID Security Theorems
// ---------------------------------------------------------------------------

/// Theorem 1 (Secure-Context Enforcement): Plaintext non-localhost HTTP origins and opaque origins
/// can never pass RP ID validation for any requested `rpId`.
pub proof fn theorem_insecure_origin_always_rejected(
    scheme: OriginScheme,
    origin_host: Seq<u8>,
    requested_rp_id: Option<Seq<u8>>,
    min_labels: nat,
)
    requires
        scheme == OriginScheme::OpaqueOrOther
            || (scheme == OriginScheme::Http && !spec_is_localhost(origin_host)),
    ensures
        spec_validate_rp_id(scheme, origin_host, requested_rp_id, min_labels).is_err(),
{
}

/// Theorem 2 (Dot-Boundary Suffix Non-Spoofing): Concatenating any non-empty prefix that does not
/// end with `.` onto `rp_id` (such as `"evil" + "example.com" == "evilexample.com"`) is ALWAYS
/// rejected by `spec_is_registrable_domain_suffix`.
pub proof fn theorem_dot_boundary_blocks_suffix_spoofing(prefix: Seq<u8>, rp_id: Seq<u8>)
    requires
        prefix.len() > 0,
        prefix[(prefix.len() - 1) as int] != 0x2eu8,
    ensures
        !spec_is_registrable_domain_suffix(prefix + rp_id, rp_id),
{
    let host = prefix + rp_id;
    assert(host.len() == prefix.len() + rp_id.len());
    assert(host.len() > rp_id.len());
    if host.len() > rp_id.len() + 1 {
        let split = (host.len() - rp_id.len()) as int;
        assert(split == prefix.len() as int);
        assert(host[split - 1] == prefix[(prefix.len() - 1) as int]);
        assert(host[split - 1] != 0x2eu8);
    }
}

/// Theorem 3 (Public-Suffix / eTLD Protection): Any non-`localhost` `rp_id` with fewer labels
/// than `min_registrable_labels` (e.g. `"com"` when `min_registrable_labels == 2`, or `"co.uk"`
/// when `min_registrable_labels == 3`) is unconditionally rejected.
pub proof fn theorem_public_suffix_rpid_rejected(
    scheme: OriginScheme,
    origin_host: Seq<u8>,
    rp_id: Seq<u8>,
    min_registrable_labels: nat,
)
    requires
        !spec_is_localhost(rp_id),
        spec_label_count(rp_id) < min_registrable_labels,
    ensures
        spec_validate_rp_id(scheme, origin_host, Some(rp_id), min_registrable_labels).is_err(),
{
}

/// Helper lemma: adding a `"sub."` prefix strictly increases label count, and conversely any
/// suffix starting after a dot has at most as many labels as the full host.
proof fn lemma_count_dots_split(h: Seq<u8>, idx: nat, split: nat)
    requires
        idx <= split <= h.len(),
    ensures
        spec_count_dots(h, idx) >= spec_count_dots(h.subrange(split as int, h.len() as int), 0),
    decreases h.len() - idx,
{
    if idx < split {
        lemma_count_dots_split(h, idx + 1, split);
    } else {
        let sub = h.subrange(split as int, h.len() as int);
        lemma_count_dots_subrange_eq(h, split, 0);
        assert(spec_count_dots(h, split) == spec_count_dots(sub, 0));
    }
}

proof fn lemma_count_dots_subrange_eq(h: Seq<u8>, split: nat, k: nat)
    requires
        split <= h.len(),
        k <= h.len() - split,
    ensures
        spec_count_dots(h, split + k) == spec_count_dots(h.subrange(split as int, h.len() as int), k),
    decreases h.len() - split - k,
{
    let sub = h.subrange(split as int, h.len() as int);
    if k < sub.len() {
        assert(h[(split + k) as int] == sub[k as int]);
        lemma_count_dots_subrange_eq(h, split, k + 1);
    }
}

/// Theorem 4 (Cross-Site Credential Isolation): Two distinct registrable base domains `site_a`
/// and `site_b` (each at the `min_registrable_labels` boundary, e.g. `bank.com` vs `evil.com`)
/// have strictly disjoint sets of valid `rp_id`s: no `rp_id` can validate under both!
pub proof fn theorem_cross_site_rpid_disjoint(
    site_a: Seq<u8>,
    site_b: Seq<u8>,
    rp_id: Seq<u8>,
    min_labels: nat,
)
    requires
        !(site_a =~= site_b),
        !spec_is_localhost(rp_id),
        spec_label_count(site_a) == min_labels,
        spec_label_count(site_b) == min_labels,
    ensures
        !(spec_validate_rp_id(OriginScheme::Https, site_a, Some(rp_id), min_labels).is_ok()
            && spec_validate_rp_id(OriginScheme::Https, site_b, Some(rp_id), min_labels).is_ok()),
{
    if spec_validate_rp_id(OriginScheme::Https, site_a, Some(rp_id), min_labels).is_ok()
        && spec_validate_rp_id(OriginScheme::Https, site_b, Some(rp_id), min_labels).is_ok()
    {
        assert(spec_label_count(rp_id) >= min_labels);
        if !(site_a =~= rp_id) {
            let split_a = (site_a.len() - rp_id.len()) as nat;
            assert(split_a >= 2);
            assert(site_a[(split_a - 1) as int] == 0x2eu8);
            assert(site_a.subrange(split_a as int, site_a.len() as int) =~= rp_id);
            lemma_count_dots_split(site_a, split_a, split_a);
            lemma_count_dots_strict_before_dot(site_a, 0, (split_a - 1) as nat);
            assert(spec_count_dots(site_a, 0) >= 1 + spec_count_dots(rp_id, 0));
            assert(spec_label_count(site_a) > spec_label_count(rp_id));
            assert(false);
        }
        if !(site_b =~= rp_id) {
            let split_b = (site_b.len() - rp_id.len()) as nat;
            assert(split_b >= 2);
            assert(site_b[(split_b - 1) as int] == 0x2eu8);
            assert(site_b.subrange(split_b as int, site_b.len() as int) =~= rp_id);
            lemma_count_dots_split(site_b, split_b, split_b);
            lemma_count_dots_strict_before_dot(site_b, 0, (split_b - 1) as nat);
            assert(spec_count_dots(site_b, 0) >= 1 + spec_count_dots(rp_id, 0));
            assert(spec_label_count(site_b) > spec_label_count(rp_id));
            assert(false);
        }
        assert(site_a =~= rp_id);
        assert(site_b =~= rp_id);
        assert(site_a =~= site_b);
    }
}

proof fn lemma_count_dots_strict_before_dot(h: Seq<u8>, idx: nat, dot_pos: nat)
    requires
        idx <= dot_pos < h.len(),
        h[dot_pos as int] == 0x2eu8,
    ensures
        spec_count_dots(h, idx) >= 1 + spec_count_dots(h, dot_pos + 1),
    decreases dot_pos - idx,
{
    if idx < dot_pos {
        lemma_count_dots_strict_before_dot(h, idx + 1, dot_pos);
    }
}

} // verus!
