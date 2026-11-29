//! W3C WebAuthn Level 3 §6.1 `AuthenticatorData` Binary Parser & §7.1 / §7.2 Registration and
//! Authentication Ceremony State Machine (`vwebauthn::ceremony`).
//!
//! End-to-end machine-checked theorems proved in this module:
//! - `theorem_backup_state_requires_eligibility`: W3C WebAuthn Level 3 §6.1 invariant (`BS ==> BE`);
//!   any authenticator response with `BS = 1` and `BE = 0` is unconditionally rejected.
//! - `theorem_phished_origin_or_rpid_rejected`: `authenticatorData.rpIdHash` must equal
//!   `SHA-256(effective_rp_id)` AND `effective_rp_id` must be a valid registrable-domain suffix of
//!   the secure `clientDataJSON.origin`.
//! - `theorem_uv_required_blocks_unverified_assertion`: when Relying Party policy specifies
//!   `UserVerificationRequirement::Required`, `UV == 0` is unconditionally rejected even if `UP == 1`.
//! - `theorem_cloned_authenticator_rejected`: whenever either the stored credential `sign_count` or
//!   the assertion `sign_count` is non-zero, `assertion.sign_count <= stored.sign_count` is rejected
//!   as a cloned-authenticator regression, and every accepted non-zero assertion strictly advances
//!   the stored counter (`updated.sign_count > prev.sign_count`).

use vstd::prelude::*;
use crate::cbor::{decode_cose_public_key, CborError, CoseAlg, CosePublicKey, SpecCosePublicKey};
#[cfg(verus_keep_ghost)]
use crate::cbor::{lemma_cose_entries_bounds, spec_decode_cose_public_key};
use crate::client_data::{verify_client_data, CeremonyKind, ClientDataError};
#[cfg(verus_keep_ghost)]
use crate::client_data::spec_verify_client_data;
use crate::rpid::{validate_rp_id, RpIdError, WebOrigin};
#[cfg(verus_keep_ghost)]
use crate::rpid::spec_validate_rp_id;
use crate::sha256::{be_u32, digests_equal, sha256, MAX_SHA256_INPUT_LEN};
#[cfg(verus_keep_ghost)]
use crate::sha256::{spec_be_u32, spec_sha256};

verus! {

pub const FLAG_UP: u8 = 0x01; // Bit 0: User Present
pub const FLAG_UV: u8 = 0x04; // Bit 2: User Verified
pub const FLAG_BE: u8 = 0x08; // Bit 3: Backup Eligibility (WebAuthn L3)
pub const FLAG_BS: u8 = 0x10; // Bit 4: Backup State (WebAuthn L3: requires BE == 1)
pub const FLAG_AT: u8 = 0x40; // Bit 6: Attested Credential Data included
pub const FLAG_ED: u8 = 0x80; // Bit 7: Extension data included

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UserVerificationRequirement {
    Required,
    Preferred,
    Discouraged,
}

/// Result of verifying the cryptographic signature (`ES256` or `EdDSA`) over
/// `verificationData = authenticatorData || SHA-256(clientDataJSON)` using the credential's
/// `COSE_Key` (separated cleanly from protocol/policy state, following Verdict's architecture).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignatureVerdict {
    Valid,
    Invalid,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AuthDataFlags {
    pub raw: u8,
    pub user_present: bool,
    pub user_verified: bool,
    pub backup_eligible: bool,
    pub backup_state: bool,
    pub attested_credential_data: bool,
    pub extension_data: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttestedCredentialData {
    pub aaguid: [u8; 16],
    pub credential_id: Vec<u8>,
    pub public_key: CosePublicKey,
    pub alg: CoseAlg,
}

pub ghost struct SpecAttestedCredentialData {
    pub aaguid: Seq<u8>,
    pub credential_id: Seq<u8>,
    pub public_key: SpecCosePublicKey,
    pub alg: CoseAlg,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthenticatorData {
    pub rp_id_hash: [u8; 32],
    pub flags: AuthDataFlags,
    pub sign_count: u32,
    pub attested: Option<AttestedCredentialData>,
}

pub ghost struct SpecAuthenticatorData {
    pub rp_id_hash: Seq<u8>,
    pub flags: AuthDataFlags,
    pub sign_count: u32,
    pub attested: Option<SpecAttestedCredentialData>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredCredentialRecord {
    pub rp_id: Vec<u8>,
    pub credential_id: Vec<u8>,
    pub public_key: CosePublicKey,
    pub alg: CoseAlg,
    pub sign_count: u32,
    pub backup_eligible: bool,
    pub backup_state: bool,
}

pub ghost struct SpecStoredCredentialRecord {
    pub rp_id: Seq<u8>,
    pub credential_id: Seq<u8>,
    pub public_key: SpecCosePublicKey,
    pub alg: CoseAlg,
    pub sign_count: u32,
    pub backup_eligible: bool,
    pub backup_state: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CeremonyError {
    InputTooLarge,
    RpId(RpIdError),
    ClientData(ClientDataError),
    AuthDataTooShort,
    InvalidBackupFlagsBsWithoutBe,
    UnsupportedExtensionData,
    AttestedCredHeaderTooShort,
    InvalidCredentialIdLength,
    AttestedCredIdTruncated,
    CoseKey(CborError),
    TrailingAuthDataBytes,
    MissingAttestedCredentialData,
    UnexpectedAttestedCredentialData,
    RpIdHashMismatch,
    UserPresenceRequired,
    UserVerificationRequired,
    UnknownOrMismatchedCredentialId,
    BackupEligibilityChangedAcrossAssertions,
    InvalidCryptographicSignature,
    ClonedAuthenticatorSignCountRegression,
}

pub open spec fn spec_decode_flags(b: u8) -> AuthDataFlags {
    AuthDataFlags {
        raw: b,
        user_present: (b & 0x01u8) != 0u8,
        user_verified: (b & 0x04u8) != 0u8,
        backup_eligible: (b & 0x08u8) != 0u8,
        backup_state: (b & 0x10u8) != 0u8,
        attested_credential_data: (b & 0x40u8) != 0u8,
        extension_data: (b & 0x80u8) != 0u8,
    }
}

#[inline]
pub fn decode_flags(b: u8) -> (f: AuthDataFlags)
    ensures
        f == spec_decode_flags(b),
{
    AuthDataFlags {
        raw: b,
        user_present: (b & FLAG_UP) != 0u8,
        user_verified: (b & FLAG_UV) != 0u8,
        backup_eligible: (b & FLAG_BE) != 0u8,
        backup_state: (b & FLAG_BS) != 0u8,
        attested_credential_data: (b & FLAG_AT) != 0u8,
        extension_data: (b & FLAG_ED) != 0u8,
    }
}

/// W3C WebAuthn Level 3 §6.1 / §6.5.1 binary `authenticatorData` parser specification.
/// Enforces `credIdLen` in `1..=1023` bytes, `BS ==> BE`, no unparsed trailing bytes,
/// and canonical `COSE_Key` decoding when `AT == 1`.
pub open spec fn spec_parse_authenticator_data(
    raw: Seq<u8>,
    allowed_algs: Seq<CoseAlg>,
) -> Result<SpecAuthenticatorData, CeremonyError> {
    if raw.len() < 37 {
        Err(CeremonyError::AuthDataTooShort)
    } else {
        let rp_id_hash = raw.subrange(0, 32);
        let flags = spec_decode_flags(raw[32]);
        let sign_count = spec_be_u32(raw[33], raw[34], raw[35], raw[36]);
        if flags.backup_state && !flags.backup_eligible {
            Err(CeremonyError::InvalidBackupFlagsBsWithoutBe)
        } else if flags.extension_data {
            Err(CeremonyError::UnsupportedExtensionData)
        } else if !flags.attested_credential_data {
            if raw.len() != 37 {
                Err(CeremonyError::TrailingAuthDataBytes)
            } else {
                Ok(SpecAuthenticatorData {
                    rp_id_hash,
                    flags,
                    sign_count,
                    attested: None,
                })
            }
        } else if raw.len() < 55 {
            // 37 + 16 (AAGUID) + 2 (credIdLen) = 55 minimum bytes
            Err(CeremonyError::AttestedCredHeaderTooShort)
        } else {
            let aaguid = raw.subrange(37, 53);
            let cred_len: usize = (((raw[53] as usize) << 8usize) | (raw[54] as usize)) as usize;
            if cred_len < 1 || cred_len > 1023 {
                Err(CeremonyError::InvalidCredentialIdLength)
            } else if 55 + (cred_len as nat) > raw.len() {
                Err(CeremonyError::AttestedCredIdTruncated)
            } else {
                let cose_pos: nat = 55 + (cred_len as nat);
                let cred_id = raw.subrange(55, cose_pos as int);
                match spec_decode_cose_public_key(raw, cose_pos, allowed_algs) {
                    Err(ce) => Err(CeremonyError::CoseKey(ce)),
                    Ok((pk, alg, end_pos)) => {
                        if end_pos != raw.len() {
                            Err(CeremonyError::TrailingAuthDataBytes)
                        } else {
                            Ok(SpecAuthenticatorData {
                                rp_id_hash,
                                flags,
                                sign_count,
                                attested: Some(SpecAttestedCredentialData {
                                    aaguid,
                                    credential_id: cred_id,
                                    public_key: pk,
                                    alg,
                                }),
                            })
                        }
                    }
                }
            }
        }
    }
}

pub fn parse_authenticator_data(
    raw: &[u8],
    allowed_algs: &[CoseAlg],
) -> (res: Result<AuthenticatorData, CeremonyError>)
    ensures
        match (res, spec_parse_authenticator_data(raw@, allowed_algs@)) {
            (Ok(ad), Ok(sad)) =>
                ad.rp_id_hash@ =~= sad.rp_id_hash
                && ad.flags == sad.flags
                && ad.sign_count == sad.sign_count
                && (!ad.flags.backup_state || ad.flags.backup_eligible)
                && match (ad.attested, sad.attested) {
                    (None, None) => true,
                    (Some(at), Some(sat)) =>
                        at.aaguid@ =~= sat.aaguid
                        && at.credential_id@ =~= sat.credential_id
                        && at.alg == sat.alg
                        && 1 <= at.credential_id@.len() <= 1023,
                    _ => false,
                },
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    let n = raw.len();
    if n < 37 {
        return Err(CeremonyError::AuthDataTooShort);
    }
    let mut rp_id_hash: [u8; 32] = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            n == raw@.len(),
            n >= 37,
            forall|k: int| 0 <= k < i ==> rp_id_hash@[k] == raw@[k],
        decreases 32 - i,
    {
        rp_id_hash[i] = raw[i];
        i = i + 1;
    }
    proof {
        assert(rp_id_hash@ =~= raw@.subrange(0, 32));
    }

    let flags = decode_flags(raw[32]);
    let sign_count = be_u32(raw[33], raw[34], raw[35], raw[36]);
    if flags.backup_state && !flags.backup_eligible {
        return Err(CeremonyError::InvalidBackupFlagsBsWithoutBe);
    }
    if flags.extension_data {
        return Err(CeremonyError::UnsupportedExtensionData);
    }
    if !flags.attested_credential_data {
        if n != 37 {
            return Err(CeremonyError::TrailingAuthDataBytes);
        }
        return Ok(AuthenticatorData {
            rp_id_hash,
            flags,
            sign_count,
            attested: None,
        });
    }

    if n < 55 {
        return Err(CeremonyError::AttestedCredHeaderTooShort);
    }
    let mut aaguid: [u8; 16] = [0u8; 16];
    let mut j: usize = 0;
    while j < 16
        invariant
            0 <= j <= 16,
            n == raw@.len(),
            n >= 55,
            forall|k: int| 0 <= k < j ==> aaguid@[k] == raw@[37 + k],
        decreases 16 - j,
    {
        aaguid[j] = raw[37 + j];
        j = j + 1;
    }
    proof {
        assert(aaguid@ =~= raw@.subrange(37, 53));
    }

    let cred_len: usize = ((raw[53] as usize) << 8usize) | (raw[54] as usize);
    if cred_len < 1 || cred_len > 1023 {
        return Err(CeremonyError::InvalidCredentialIdLength);
    }
    if n - 55 < cred_len {
        return Err(CeremonyError::AttestedCredIdTruncated);
    }
    let cose_pos: usize = 55 + cred_len;
    let mut credential_id: Vec<u8> = Vec::with_capacity(cred_len);
    let mut c_idx: usize = 0;
    while c_idx < cred_len
        invariant
            0 <= c_idx <= cred_len,
            cose_pos == 55 + cred_len,
            cose_pos <= n,
            n == raw@.len(),
            credential_id@.len() == c_idx,
            forall|k: int| 0 <= k < c_idx ==> credential_id@[k] == raw@[55 + k],
        decreases cred_len - c_idx,
    {
        credential_id.push(raw[55 + c_idx]);
        c_idx = c_idx + 1;
    }
    proof {
        assert(credential_id@ =~= raw@.subrange(55, cose_pos as int));
    }

    let (public_key, alg, end_pos) = match decode_cose_public_key(raw, cose_pos, allowed_algs) {
        Ok(res) => res,
        Err(ce) => return Err(CeremonyError::CoseKey(ce)),
    };
    if end_pos != n {
        return Err(CeremonyError::TrailingAuthDataBytes);
    }
    Ok(AuthenticatorData {
        rp_id_hash,
        flags,
        sign_count,
        attested: Some(AttestedCredentialData {
            aaguid,
            credential_id,
            public_key,
            alg,
        }),
    })
}

pub open spec fn spec_uv_satisfied(
    uv_policy: UserVerificationRequirement,
    flags: AuthDataFlags,
) -> bool {
    match uv_policy {
        UserVerificationRequirement::Required => flags.user_verified,
        UserVerificationRequirement::Preferred => true,
        UserVerificationRequirement::Discouraged => true,
    }
}

/// Construct the exact W3C WebAuthn §7.2 step 19-20 signed payload:
/// `verificationData = authenticatorData || SHA-256(clientDataJSON)`.
pub open spec fn spec_verification_data(auth_data_raw: Seq<u8>, client_data_raw: Seq<u8>) -> Seq<u8>
    recommends
        client_data_raw.len() <= MAX_SHA256_INPUT_LEN,
{
    auth_data_raw + spec_sha256(client_data_raw)
}

pub fn build_verification_data(auth_data_raw: &[u8], client_data_raw: &[u8]) -> (out: Vec<u8>)
    requires
        auth_data_raw@.len() <= 65536,
        client_data_raw@.len() <= MAX_SHA256_INPUT_LEN,
    ensures
        out@ =~= spec_verification_data(auth_data_raw@, client_data_raw@),
        out@.len() == auth_data_raw@.len() + 32,
{
    let client_hash = sha256(client_data_raw);
    let n = auth_data_raw.len();
    let mut out: Vec<u8> = Vec::with_capacity(n + 32);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == auth_data_raw@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == auth_data_raw@[k],
        decreases n - i,
    {
        out.push(auth_data_raw[i]);
        i = i + 1;
    }
    proof {
        assert(out@ =~= auth_data_raw@);
    }
    let mut j: usize = 0;
    while j < 32
        invariant
            0 <= j <= 32,
            client_hash@ =~= spec_sha256(client_data_raw@),
            out@.len() == auth_data_raw@.len() + j,
            out@ =~= auth_data_raw@ + client_hash@.subrange(0, j as int),
        decreases 32 - j,
    {
        out.push(client_hash[j]);
        j = j + 1;
        proof {
            assert(out@ =~= auth_data_raw@ + client_hash@.subrange(0, j as int));
        }
    }
    proof {
        assert(client_hash@.subrange(0, 32) =~= client_hash@);
        assert(out@ =~= spec_verification_data(auth_data_raw@, client_data_raw@));
    }
    out
}

/// Pure mathematical specification of W3C WebAuthn Level 3 §7.1 Registration Ceremony.
pub open spec fn spec_verify_registration(
    origin: &WebOrigin,
    expected_origin_serialized: Seq<u8>,
    requested_rp_id: Option<Seq<u8>>,
    min_registrable_labels: nat,
    expected_challenge: Seq<u8>,
    allow_cross_origin: bool,
    uv_policy: UserVerificationRequirement,
    allowed_algs: Seq<CoseAlg>,
    client_data_raw: Seq<u8>,
    auth_data_raw: Seq<u8>,
) -> Result<SpecStoredCredentialRecord, CeremonyError> {
    if client_data_raw.len() > MAX_SHA256_INPUT_LEN || auth_data_raw.len() > 65536 {
        Err(CeremonyError::InputTooLarge)
    } else {
        match spec_validate_rp_id(origin.scheme, origin.host@, requested_rp_id, min_registrable_labels) {
            Err(re) => Err(CeremonyError::RpId(re)),
            Ok(effective_rp_id) => match spec_verify_client_data(
                client_data_raw,
                CeremonyKind::Create,
                expected_challenge,
                expected_origin_serialized,
                allow_cross_origin,
            ) {
                Err(ce) => Err(CeremonyError::ClientData(ce)),
                Ok(_cd) => match spec_parse_authenticator_data(auth_data_raw, allowed_algs) {
                    Err(ae) => Err(ae),
                    Ok(ad) => {
                        let expected_rp_hash = spec_sha256(effective_rp_id);
                        if !(ad.rp_id_hash =~= expected_rp_hash) {
                            Err(CeremonyError::RpIdHashMismatch)
                        } else if !ad.flags.user_present {
                            Err(CeremonyError::UserPresenceRequired)
                        } else if !spec_uv_satisfied(uv_policy, ad.flags) {
                            Err(CeremonyError::UserVerificationRequired)
                        } else {
                            match ad.attested {
                                None => Err(CeremonyError::MissingAttestedCredentialData),
                                Some(att) => Ok(SpecStoredCredentialRecord {
                                    rp_id: effective_rp_id,
                                    credential_id: att.credential_id,
                                    public_key: att.public_key,
                                    alg: att.alg,
                                    sign_count: ad.sign_count,
                                    backup_eligible: ad.flags.backup_eligible,
                                    backup_state: ad.flags.backup_state,
                                }),
                            }
                        }
                    }
                },
            },
        }
    }
}

pub fn verify_registration(
    origin: &WebOrigin,
    expected_origin_serialized: &[u8],
    requested_rp_id: Option<&[u8]>,
    min_registrable_labels: usize,
    expected_challenge: &[u8],
    allow_cross_origin: bool,
    uv_policy: UserVerificationRequirement,
    allowed_algs: &[CoseAlg],
    client_data_raw: &[u8],
    auth_data_raw: &[u8],
) -> (res: Result<StoredCredentialRecord, CeremonyError>)
    ensures
        match (
            res,
            spec_verify_registration(
                origin,
                expected_origin_serialized@,
                match requested_rp_id { Some(s) => Some(s@), None => None },
                min_registrable_labels as nat,
                expected_challenge@,
                allow_cross_origin,
                uv_policy,
                allowed_algs@,
                client_data_raw@,
                auth_data_raw@,
            ),
        ) {
            (Ok(rec), Ok(srec)) =>
                rec.rp_id@ =~= srec.rp_id
                && rec.credential_id@ =~= srec.credential_id
                && rec.alg == srec.alg
                && rec.sign_count == srec.sign_count
                && rec.backup_eligible == srec.backup_eligible
                && rec.backup_state == srec.backup_state
                && (!rec.backup_state || rec.backup_eligible),
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    if client_data_raw.len() > MAX_SHA256_INPUT_LEN || auth_data_raw.len() > 65536 {
        return Err(CeremonyError::InputTooLarge);
    }
    let effective_rp_id = match validate_rp_id(origin, requested_rp_id, min_registrable_labels) {
        Ok(rp) => rp,
        Err(re) => return Err(CeremonyError::RpId(re)),
    };
    let _cd = match verify_client_data(
        client_data_raw,
        CeremonyKind::Create,
        expected_challenge,
        expected_origin_serialized,
        allow_cross_origin,
    ) {
        Ok(c) => c,
        Err(ce) => return Err(CeremonyError::ClientData(ce)),
    };
    let ad = match parse_authenticator_data(auth_data_raw, allowed_algs) {
        Ok(a) => a,
        Err(ae) => return Err(ae),
    };
    let expected_rp_hash = sha256(&effective_rp_id);
    if !digests_equal(&ad.rp_id_hash, &expected_rp_hash) {
        return Err(CeremonyError::RpIdHashMismatch);
    }
    if !ad.flags.user_present {
        return Err(CeremonyError::UserPresenceRequired);
    }
    let uv_ok = match uv_policy {
        UserVerificationRequirement::Required => ad.flags.user_verified,
        UserVerificationRequirement::Preferred => true,
        UserVerificationRequirement::Discouraged => true,
    };
    if !uv_ok {
        return Err(CeremonyError::UserVerificationRequired);
    }
    match ad.attested {
        None => Err(CeremonyError::MissingAttestedCredentialData),
        Some(att) => Ok(StoredCredentialRecord {
            rp_id: effective_rp_id,
            credential_id: att.credential_id,
            public_key: att.public_key,
            alg: att.alg,
            sign_count: ad.sign_count,
            backup_eligible: ad.flags.backup_eligible,
            backup_state: ad.flags.backup_state,
        }),
    }
}

pub open spec fn spec_record_view(r: &StoredCredentialRecord) -> SpecStoredCredentialRecord {
    SpecStoredCredentialRecord {
        rp_id: r.rp_id@,
        credential_id: r.credential_id@,
        public_key: match r.public_key {
            CosePublicKey::Es256 { x, y } => SpecCosePublicKey::Es256 { x: x@, y: y@ },
            CosePublicKey::Ed25519 { x } => SpecCosePublicKey::Ed25519 { x: x@ },
        },
        alg: r.alg,
        sign_count: r.sign_count,
        backup_eligible: r.backup_eligible,
        backup_state: r.backup_state,
    }
}

/// Pure mathematical specification of W3C WebAuthn Level 3 §7.2 Authentication Assertion Ceremony.
/// Enforces RP ID origin binding, `clientDataJSON` `"webauthn.get"` + challenge + origin,
/// `credential_id` match, `rpIdHash == SHA-256(stored.rp_id)`, `UP`, `UV`, immutable `BE`
/// (backup eligibility cannot flip after registration per §7.2 step 19), cryptographic signature
/// verdict over `authenticatorData || SHA-256(clientDataJSON)`, and strict `signCount` progression!
pub open spec fn spec_verify_authentication(
    origin: &WebOrigin,
    expected_origin_serialized: Seq<u8>,
    requested_rp_id: Option<Seq<u8>>,
    min_registrable_labels: nat,
    expected_challenge: Seq<u8>,
    allow_cross_origin: bool,
    uv_policy: UserVerificationRequirement,
    stored: SpecStoredCredentialRecord,
    asserted_credential_id: Seq<u8>,
    client_data_raw: Seq<u8>,
    auth_data_raw: Seq<u8>,
    sig_verdict: SignatureVerdict,
) -> Result<(SpecStoredCredentialRecord, Seq<u8>), CeremonyError> {
    if client_data_raw.len() > MAX_SHA256_INPUT_LEN
        || auth_data_raw.len() > 65536
        || stored.rp_id.len() > MAX_SHA256_INPUT_LEN
    {
        Err(CeremonyError::InputTooLarge)
    } else {
        match spec_validate_rp_id(origin.scheme, origin.host@, requested_rp_id, min_registrable_labels) {
            Err(re) => Err(CeremonyError::RpId(re)),
            Ok(effective_rp_id) => {
                if !(effective_rp_id =~= stored.rp_id)
                    || !(asserted_credential_id =~= stored.credential_id)
                {
                    Err(CeremonyError::UnknownOrMismatchedCredentialId)
                } else {
                    match spec_verify_client_data(
                        client_data_raw,
                        CeremonyKind::Get,
                        expected_challenge,
                        expected_origin_serialized,
                        allow_cross_origin,
                    ) {
                        Err(ce) => Err(CeremonyError::ClientData(ce)),
                        Ok(_cd) => match spec_parse_authenticator_data(auth_data_raw, seq![stored.alg]) {
                            Err(ae) => Err(ae),
                            Ok(ad) => {
                                if ad.attested.is_some() {
                                    Err(CeremonyError::UnexpectedAttestedCredentialData)
                                } else if !(ad.rp_id_hash =~= spec_sha256(effective_rp_id)) {
                                    Err(CeremonyError::RpIdHashMismatch)
                                } else if !ad.flags.user_present {
                                    Err(CeremonyError::UserPresenceRequired)
                                } else if !spec_uv_satisfied(uv_policy, ad.flags) {
                                    Err(CeremonyError::UserVerificationRequired)
                                } else if ad.flags.backup_eligible != stored.backup_eligible {
                                    Err(CeremonyError::BackupEligibilityChangedAcrossAssertions)
                                } else if sig_verdict != SignatureVerdict::Valid {
                                    Err(CeremonyError::InvalidCryptographicSignature)
                                } else if (stored.sign_count > 0u32 || ad.sign_count > 0u32)
                                    && ad.sign_count <= stored.sign_count
                                {
                                    Err(CeremonyError::ClonedAuthenticatorSignCountRegression)
                                } else {
                                    let vdata = spec_verification_data(auth_data_raw, client_data_raw);
                                    let updated = SpecStoredCredentialRecord {
                                        sign_count: ad.sign_count,
                                        backup_state: ad.flags.backup_state,
                                        ..stored
                                    };
                                    Ok((updated, vdata))
                                }
                            }
                        },
                    }
                }
            }
        }
    }
}

fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ =~= b@),
{
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == a@.len(),
            n == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    {
        if a[i] != b[i] {
            proof {
                assert(!(a@ =~= b@));
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

fn clone_vec_u8(src: &[u8]) -> (out: Vec<u8>)
    ensures
        out@ =~= src@,
{
    let n = src.len();
    let mut out: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == src@[k],
        decreases n - i,
    {
        out.push(src[i]);
        i = i + 1;
    }
    proof {
        assert(out@ =~= src@);
    }
    out
}

pub fn verify_authentication(
    origin: &WebOrigin,
    expected_origin_serialized: &[u8],
    requested_rp_id: Option<&[u8]>,
    min_registrable_labels: usize,
    expected_challenge: &[u8],
    allow_cross_origin: bool,
    uv_policy: UserVerificationRequirement,
    stored: &StoredCredentialRecord,
    asserted_credential_id: &[u8],
    client_data_raw: &[u8],
    auth_data_raw: &[u8],
    sig_verdict: SignatureVerdict,
) -> (res: Result<(StoredCredentialRecord, Vec<u8>), CeremonyError>)
    ensures
        match (
            res,
            spec_verify_authentication(
                origin,
                expected_origin_serialized@,
                match requested_rp_id { Some(s) => Some(s@), None => None },
                min_registrable_labels as nat,
                expected_challenge@,
                allow_cross_origin,
                uv_policy,
                spec_record_view(stored),
                asserted_credential_id@,
                client_data_raw@,
                auth_data_raw@,
                sig_verdict,
            ),
        ) {
            (Ok((upd, vd)), Ok((supd, svd))) =>
                upd.rp_id@ =~= supd.rp_id
                && upd.credential_id@ =~= supd.credential_id
                && upd.alg == supd.alg
                && upd.sign_count == supd.sign_count
                && upd.backup_eligible == supd.backup_eligible
                && upd.backup_state == supd.backup_state
                && vd@ =~= svd,
            (Err(e), Err(se)) => e == se,
            _ => false,
        },
{
    if client_data_raw.len() > MAX_SHA256_INPUT_LEN
        || auth_data_raw.len() > 65536
        || stored.rp_id.len() > MAX_SHA256_INPUT_LEN
    {
        return Err(CeremonyError::InputTooLarge);
    }
    let effective_rp_id = match validate_rp_id(origin, requested_rp_id, min_registrable_labels) {
        Ok(rp) => rp,
        Err(re) => return Err(CeremonyError::RpId(re)),
    };
    let ok_rp = bytes_eq(&effective_rp_id, &stored.rp_id);
    let ok_cred = bytes_eq(asserted_credential_id, &stored.credential_id);
    if !ok_rp || !ok_cred {
        return Err(CeremonyError::UnknownOrMismatchedCredentialId);
    }
    proof {
        assert(effective_rp_id@ == stored.rp_id@);
        assert(asserted_credential_id@ == stored.credential_id@);
    }
    let _cd = match verify_client_data(
        client_data_raw,
        CeremonyKind::Get,
        expected_challenge,
        expected_origin_serialized,
        allow_cross_origin,
    ) {
        Ok(c) => c,
        Err(ce) => return Err(CeremonyError::ClientData(ce)),
    };
    let single_alg: [CoseAlg; 1] = [stored.alg];
    proof {
        assert(single_alg@ =~= seq![stored.alg]);
        assert(single_alg@ == seq![stored.alg]);
    }
    let ad = match parse_authenticator_data(auth_data_raw, &single_alg) {
        Ok(a) => a,
        Err(ae) => return Err(ae),
    };
    if ad.attested.is_some() {
        return Err(CeremonyError::UnexpectedAttestedCredentialData);
    }
    let expected_rp_hash = sha256(&effective_rp_id);
    let rp_hash_ok = digests_equal(&ad.rp_id_hash, &expected_rp_hash);
    proof {
        let sad = spec_parse_authenticator_data(auth_data_raw@, seq![stored.alg]).unwrap();
        assert(ad.rp_id_hash@ == sad.rp_id_hash);
        assert(expected_rp_hash@ == spec_sha256(effective_rp_id@));
        assert(rp_hash_ok == (sad.rp_id_hash =~= spec_sha256(effective_rp_id@)));
    }
    if !rp_hash_ok {
        return Err(CeremonyError::RpIdHashMismatch);
    }
    if !ad.flags.user_present {
        return Err(CeremonyError::UserPresenceRequired);
    }
    let uv_ok = match uv_policy {
        UserVerificationRequirement::Required => ad.flags.user_verified,
        UserVerificationRequirement::Preferred => true,
        UserVerificationRequirement::Discouraged => true,
    };
    if !uv_ok {
        return Err(CeremonyError::UserVerificationRequired);
    }
    if ad.flags.backup_eligible != stored.backup_eligible {
        return Err(CeremonyError::BackupEligibilityChangedAcrossAssertions);
    }
    match sig_verdict {
        SignatureVerdict::Valid => {}
        SignatureVerdict::Invalid => return Err(CeremonyError::InvalidCryptographicSignature),
    }
    if (stored.sign_count > 0u32 || ad.sign_count > 0u32) && ad.sign_count <= stored.sign_count {
        return Err(CeremonyError::ClonedAuthenticatorSignCountRegression);
    }

    let vdata = build_verification_data(auth_data_raw, client_data_raw);
    let pk_copy = match &stored.public_key {
        CosePublicKey::Es256 { x, y } => CosePublicKey::Es256 { x: *x, y: *y },
        CosePublicKey::Ed25519 { x } => CosePublicKey::Ed25519 { x: *x },
    };
    let updated = StoredCredentialRecord {
        rp_id: clone_vec_u8(&stored.rp_id),
        credential_id: clone_vec_u8(&stored.credential_id),
        public_key: pk_copy,
        alg: stored.alg,
        sign_count: ad.sign_count,
        backup_eligible: stored.backup_eligible,
        backup_state: ad.flags.backup_state,
    };
    Ok((updated, vdata))
}

// ---------------------------------------------------------------------------
// End-to-End Ceremony Security Theorems
// ---------------------------------------------------------------------------

/// Theorem 1 (WebAuthn Level 3 §6.1 Backup State Invariant): No authenticator response with
/// `BS = 1` (Backed Up) and `BE = 0` (Not Backup Eligible) can ever parse or pass a ceremony.
pub proof fn theorem_backup_state_requires_eligibility(
    raw: Seq<u8>,
    allowed_algs: Seq<CoseAlg>,
)
    requires
        raw.len() >= 37,
        spec_decode_flags(raw[32]).backup_state,
        !spec_decode_flags(raw[32]).backup_eligible,
    ensures
        spec_parse_authenticator_data(raw, allowed_algs)
            == Err::<SpecAuthenticatorData, CeremonyError>(CeremonyError::InvalidBackupFlagsBsWithoutBe),
{
}

/// Theorem 2 (Anti-Phishing Origin & RP ID Hash Binding): Every accepted assertion is bound both
/// to a valid registrable-domain `effective_rp_id` of `origin` AND to `SHA-256(stored.rp_id)`.
pub proof fn theorem_phished_origin_or_rpid_rejected(
    origin: &WebOrigin,
    expected_origin_serialized: Seq<u8>,
    requested_rp_id: Option<Seq<u8>>,
    min_registrable_labels: nat,
    expected_challenge: Seq<u8>,
    allow_cross_origin: bool,
    uv_policy: UserVerificationRequirement,
    stored: SpecStoredCredentialRecord,
    asserted_credential_id: Seq<u8>,
    client_data_raw: Seq<u8>,
    auth_data_raw: Seq<u8>,
    sig_verdict: SignatureVerdict,
)
    ensures
        match spec_verify_authentication(
            origin,
            expected_origin_serialized,
            requested_rp_id,
            min_registrable_labels,
            expected_challenge,
            allow_cross_origin,
            uv_policy,
            stored,
            asserted_credential_id,
            client_data_raw,
            auth_data_raw,
            sig_verdict,
        ) {
            Ok((updated, vdata)) =>
                spec_validate_rp_id(origin.scheme, origin.host@, requested_rp_id, min_registrable_labels)
                    == Ok::<Seq<u8>, RpIdError>(stored.rp_id)
                && auth_data_raw.len() == 37
                && auth_data_raw.subrange(0, 32) =~= spec_sha256(stored.rp_id)
                && sig_verdict == SignatureVerdict::Valid
                && vdata =~= spec_verification_data(auth_data_raw, client_data_raw)
                && updated.backup_eligible == stored.backup_eligible,
            Err(_) => true,
        },
{
    lemma_cose_entries_bounds(auth_data_raw, 0, 0, crate::cbor::SpecCoseFields {
        kty: None, alg: None, crv: None, x: None, y: None,
    });
}

/// Theorem 3 (User Verification Policy Soundness): Under `UserVerificationRequirement::Required`,
/// any assertion without `UV == 1` (`0x04` flag bit) is unconditionally rejected.
pub proof fn theorem_uv_required_blocks_unverified_assertion(
    origin: &WebOrigin,
    expected_origin_serialized: Seq<u8>,
    requested_rp_id: Option<Seq<u8>>,
    min_registrable_labels: nat,
    expected_challenge: Seq<u8>,
    allow_cross_origin: bool,
    stored: SpecStoredCredentialRecord,
    asserted_credential_id: Seq<u8>,
    client_data_raw: Seq<u8>,
    auth_data_raw: Seq<u8>,
    sig_verdict: SignatureVerdict,
)
    requires
        auth_data_raw.len() >= 37,
        !spec_decode_flags(auth_data_raw[32]).user_verified,
    ensures
        spec_verify_authentication(
            origin,
            expected_origin_serialized,
            requested_rp_id,
            min_registrable_labels,
            expected_challenge,
            allow_cross_origin,
            UserVerificationRequirement::Required,
            stored,
            asserted_credential_id,
            client_data_raw,
            auth_data_raw,
            sig_verdict,
        ).is_err(),
{
}

/// Theorem 4 (Clone Detection & Strict Sign-Count Progression): Whenever `stored.sign_count > 0`
/// (a hardware/synced authenticator implementing a signature counter), no assertion can succeed
/// unless its `sign_count` is strictly greater than `stored.sign_count`, strictly advancing the
/// persisted counter (`updated.sign_count > stored.sign_count`).
pub proof fn theorem_cloned_authenticator_rejected(
    origin: &WebOrigin,
    expected_origin_serialized: Seq<u8>,
    requested_rp_id: Option<Seq<u8>>,
    min_registrable_labels: nat,
    expected_challenge: Seq<u8>,
    allow_cross_origin: bool,
    uv_policy: UserVerificationRequirement,
    stored: SpecStoredCredentialRecord,
    asserted_credential_id: Seq<u8>,
    client_data_raw: Seq<u8>,
    auth_data_raw: Seq<u8>,
    sig_verdict: SignatureVerdict,
)
    requires
        stored.sign_count > 0u32,
    ensures
        match spec_verify_authentication(
            origin,
            expected_origin_serialized,
            requested_rp_id,
            min_registrable_labels,
            expected_challenge,
            allow_cross_origin,
            uv_policy,
            stored,
            asserted_credential_id,
            client_data_raw,
            auth_data_raw,
            sig_verdict,
        ) {
            Ok((updated, _)) => updated.sign_count > stored.sign_count,
            Err(_) => true,
        },
{
}

} // verus!
