//! `vwebauthn`: Formally verified W3C WebAuthn Level 3 (`w3c/webauthn@e6a871b23fb5ed6fdbf7cb0e6cb64db15c2b9e38` /
//! RFC 8949 Deterministic CBOR / RFC 9052-9053 COSE / FIPS 180-4 SHA-256) relying-party origin policy,
//! `CollectedClientData` verifier, canonical CBOR & COSE_Key decoder, and registration/assertion ceremony
//! state machine.
#![forbid(unsafe_code)]

pub mod sha256;
pub mod base64url;
pub mod rpid;
pub mod client_data;
pub mod cbor;
pub mod ceremony;
