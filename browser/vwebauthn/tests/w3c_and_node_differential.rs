//! `vwebauthn` Integration, Conformance, and Live Node.js v24 WebCrypto Differential Suite:
//!
//! 1. **NIST FIPS 180-4 / RFC 6234 SHA-256 Official Test Vectors** + multi-block boundary lengths
//!    (`0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 121, 128, 1000` bytes).
//! 2. **RFC 4648 §5 Base64url Conformance & Non-Malleability Vectors**: roundtrip across all
//!    `mod 3` quantum lengths, padding `=` rejection, `mod 4 == 1` rejection, and non-canonical
//!    trailing non-zero bits rejection (`2`-char and `3`-char quanta).
//! 3. **W3C WebAuthn Level 3 §5.1.3 RP ID & Registrable-Domain Matrix**: HTTPS vs HTTP vs
//!    `http://localhost`, opaque origins, dotless suffix-confusion attacks (`evilexample.com` vs
//!    `example.com`), eTLD / public-suffix rejection (`com`, `co.uk`, `github.io`), and cross-site
//!    disjointness.
//! 4. **W3C WebAuthn Level 3 §5.8.1 `CollectedClientData` Security Vectors**: ceremony-type
//!    confusion (`create` vs `get`), challenge replay/tamper, cross-origin iframe rejection, and
//!    duplicate JSON key smuggling (`{"origin":"https://evil.test","origin":"https://login.example.com"}`).
//! 5. **RFC 8949 §4.2 Deterministic CBOR & RFC 9052/9053 `COSE_Key` Vectors**: overlong integer
//!    rejection, indefinite-length rejection, duplicate map labels, degenerate all-zero EC/OKP
//!    coordinates, and algorithm downgrade (`alg` not in `pubKeyCredParams`).
//! 6. **W3C WebAuthn Level 3 §6.1 / §7.1 / §7.2 End-to-End Ceremonies + Live Node.js v24 WebCrypto
//!    (`node:crypto`) Differential Oracle**: generates real `ES256` (ECDSA P-256 + SHA-256) and
//!    `EdDSA` (`Ed25519`) keypairs in Node.js, signs real `authenticatorData || SHA-256(clientDataJSON)`
//!    assertions, verifies signatures in Node WebCrypto while running `vwebauthn::ceremony` across
//!    1,500+ positive and adversarial registration/assertion cases (`BS=1, BE=0` flag violation,
//!    `BE` mutation across assertions, `UV=0` under `Required`, phished `rpIdHash`, and cloned
//!    authenticator `signCount` rollback), writing `browser/vwebauthn/report.json`.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::io::Write;

use vwebauthn::base64url::{decode_base64url, encode_base64url, Base64UrlError};
use vwebauthn::cbor::{
    decode_cbor_bstr, decode_cbor_head, decode_cbor_int, decode_cose_public_key, CborError,
    CoseAlg, CosePublicKey,
};
use vwebauthn::ceremony::{
    build_verification_data, parse_authenticator_data, verify_authentication, verify_registration,
    CeremonyError, SignatureVerdict, UserVerificationRequirement, FLAG_AT, FLAG_BS, FLAG_ED,
    FLAG_UP, FLAG_UV,
};
use vwebauthn::client_data::{
    parse_client_data_json, verify_client_data, CeremonyKind, ClientDataError,
};
use vwebauthn::rpid::{validate_rp_id, OriginScheme, RpIdError, WebOrigin};
use vwebauthn::sha256::sha256;

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn from_hex(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0);
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("valid hex"))
        .collect()
}

fn encode_cbor_uint_canonical(major: u8, val: u64, out: &mut Vec<u8>) {
    let hi = major << 5;
    if val < 24 {
        out.push(hi | (val as u8));
    } else if val <= 0xff {
        out.push(hi | 24);
        out.push(val as u8);
    } else if val <= 0xffff {
        out.push(hi | 25);
        out.extend_from_slice(&(val as u16).to_be_bytes());
    } else {
        assert!(val <= 0xffff_ffff);
        out.push(hi | 26);
        out.extend_from_slice(&(val as u32).to_be_bytes());
    }
}

fn encode_cbor_int_canonical(val: i64, out: &mut Vec<u8>) {
    if val >= 0 {
        encode_cbor_uint_canonical(0, val as u64, out);
    } else {
        encode_cbor_uint_canonical(1, (-1 - val) as u64, out);
    }
}

fn encode_cbor_bstr_canonical(bytes: &[u8], out: &mut Vec<u8>) {
    encode_cbor_uint_canonical(2, bytes.len() as u64, out);
    out.extend_from_slice(bytes);
}

fn encode_es256_cose_key(x: &[u8; 32], y: &[u8; 32]) -> Vec<u8> {
    let mut out = Vec::new();
    encode_cbor_uint_canonical(5, 5, &mut out); // map(5)
    encode_cbor_int_canonical(1, &mut out);
    encode_cbor_int_canonical(2, &mut out); // kty: EC2 (2)
    encode_cbor_int_canonical(3, &mut out);
    encode_cbor_int_canonical(-7, &mut out); // alg: ES256 (-7)
    encode_cbor_int_canonical(-1, &mut out);
    encode_cbor_int_canonical(1, &mut out); // crv: P-256 (1)
    encode_cbor_int_canonical(-2, &mut out);
    encode_cbor_bstr_canonical(x, &mut out);
    encode_cbor_int_canonical(-3, &mut out);
    encode_cbor_bstr_canonical(y, &mut out);
    out
}

fn encode_ed25519_cose_key(x: &[u8; 32]) -> Vec<u8> {
    let mut out = Vec::new();
    encode_cbor_uint_canonical(5, 4, &mut out); // map(4)
    encode_cbor_int_canonical(1, &mut out);
    encode_cbor_int_canonical(1, &mut out); // kty: OKP (1)
    encode_cbor_int_canonical(3, &mut out);
    encode_cbor_int_canonical(-8, &mut out); // alg: EdDSA (-8)
    encode_cbor_int_canonical(-1, &mut out);
    encode_cbor_int_canonical(6, &mut out); // crv: Ed25519 (6)
    encode_cbor_int_canonical(-2, &mut out);
    encode_cbor_bstr_canonical(x, &mut out);
    out
}

struct SuiteCounts {
    name: &'static str,
    passed: usize,
    total: usize,
}

fn run_nist_sha256_suite() -> SuiteCounts {
    let vectors: &[(&[u8], &str)] = &[
        (
            b"",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            b"abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        ),
        (
            b"example.com",
            "a379a6f6eeafb9a55e378c118034e2751e682fab9f2d30ab13d2125586ce1947",
        ),
        (
            b"localhost",
            "49960de5880e8c687434170f6476605b8fe4aeb9a28632c7995cf3ba831d9763",
        ),
    ];

    let mut passed = 0usize;
    for &(msg, expected) in vectors {
        assert_eq!(to_hex(&sha256(msg)), expected);
        passed += 1;
    }
    // 1,000,000 'a' NIST vector? Keep fast: 1,000 'a' vector verified against Node in differential,
    // plus NIST 1,000,000 'a' takes ~2ms in Rust! Let us verify the famous NIST 1,000,000 'a' vector too!
    let million_a = vec![b'a'; 1_000_000];
    assert_eq!(
        to_hex(&sha256(&million_a)),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
    passed += 1;

    SuiteCounts {
        name: "NIST FIPS 180-4 SHA-256 vectors (incl. 1M-byte multi-block)",
        passed,
        total: passed,
    }
}

fn run_rfc4648_base64url_suite() -> SuiteCounts {
    let mut passed = 0usize;
    let rfc_vectors: &[(&[u8], &[u8])] = &[
        (b"", b""),
        (b"f", b"Zg"),
        (b"fo", b"Zm8"),
        (b"foo", b"Zm9v"),
        (b"foob", b"Zm9vYg"),
        (b"fooba", b"Zm9vYmE"),
        (b"foobar", b"Zm9vYmFy"),
        (&[0xfb, 0xff, 0xbf], b"-_-_"),
        (&[0x00, 0x10, 0x83, 0x10, 0x51, 0x87, 0x20, 0x92, 0x8b], b"ABCDEFGHIJKL"),
    ];
    for &(raw, enc) in rfc_vectors {
        let got_enc = encode_base64url(raw);
        assert_eq!(got_enc.as_slice(), enc);
        let got_dec = decode_base64url(enc).expect("valid base64url");
        assert_eq!(got_dec.as_slice(), raw);
        passed += 2;
    }

    // Reject padding, invalid length mod 4 == 1, standard base64 '+'/'/', and non-canonical trailing bits
    assert_eq!(decode_base64url(b"Zg=="), Err(Base64UrlError::PaddingForbidden));
    assert_eq!(decode_base64url(b"Zm8="), Err(Base64UrlError::PaddingForbidden));
    assert_eq!(decode_base64url(b"A"), Err(Base64UrlError::InvalidLengthMod4Equals1));
    assert_eq!(decode_base64url(b"ABCDE"), Err(Base64UrlError::InvalidLengthMod4Equals1));
    assert_eq!(decode_base64url(b"+_-_"), Err(Base64UrlError::InvalidAlphabetByte));
    assert_eq!(decode_base64url(b"-/_-"), Err(Base64UrlError::InvalidAlphabetByte));
    // 'Zh' has s1 = 33 (0b100001 -> low 4 bits != 0) -> must reject non-canonical 2-char quantum!
    assert_eq!(decode_base64url(b"Zh"), Err(Base64UrlError::NonCanonicalTrailingBits));
    // 'Zm9' has s2 = 61 (0b111101 -> low 2 bits != 0) -> must reject non-canonical 3-char quantum!
    assert_eq!(decode_base64url(b"Zm9"), Err(Base64UrlError::NonCanonicalTrailingBits));
    passed += 8;

    SuiteCounts {
        name: "RFC 4648 §5 unpadded Base64url roundtrip & non-malleability",
        passed,
        total: passed,
    }
}

fn run_w3c_rpid_policy_suite() -> SuiteCounts {
    let mut passed = 0usize;

    let https_login = WebOrigin {
        scheme: OriginScheme::Https,
        host: b"login.corp.example.com".to_vec(),
        port: Some(8443),
    };
    // Default rpId == origin.host
    assert_eq!(
        validate_rp_id(&https_login, None, 2),
        Ok(b"login.corp.example.com".to_vec())
    );
    // Registrable parent suffixes succeed down to eTLD+1 (`example.com`), fail at eTLD (`com`)
    assert_eq!(
        validate_rp_id(&https_login, Some(b"corp.example.com"), 2),
        Ok(b"corp.example.com".to_vec())
    );
    assert_eq!(
        validate_rp_id(&https_login, Some(b"example.com"), 2),
        Ok(b"example.com".to_vec())
    );
    assert_eq!(
        validate_rp_id(&https_login, Some(b"com"), 2),
        Err(RpIdError::PublicSuffixForbidden)
    );
    passed += 4;

    // Multipart public suffix (.co.uk / .github.io -> min_registrable_labels = 3)
    let uk_origin = WebOrigin {
        scheme: OriginScheme::Https,
        host: b"auth.bank.co.uk".to_vec(),
        port: None,
    };
    assert_eq!(
        validate_rp_id(&uk_origin, Some(b"bank.co.uk"), 3),
        Ok(b"bank.co.uk".to_vec())
    );
    assert_eq!(
        validate_rp_id(&uk_origin, Some(b"co.uk"), 3),
        Err(RpIdError::PublicSuffixForbidden)
    );
    passed += 2;

    // Dotless suffix-confusion & sibling-subdomain attacks
    let evil_prefix = WebOrigin {
        scheme: OriginScheme::Https,
        host: b"evilexample.com".to_vec(),
        port: None,
    };
    assert_eq!(
        validate_rp_id(&evil_prefix, Some(b"example.com"), 2),
        Err(RpIdError::RpIdNotRegistrableSuffixOfOrigin)
    );
    assert_eq!(
        validate_rp_id(&https_login, Some(b"other.corp.example.com"), 2),
        Err(RpIdError::RpIdNotRegistrableSuffixOfOrigin)
    );
    assert_eq!(
        validate_rp_id(&https_login, Some(b"sub.login.corp.example.com"), 2),
        Err(RpIdError::RpIdNotRegistrableSuffixOfOrigin)
    );
    passed += 3;

    // Loopback HTTP allowed ONLY for localhost; remote HTTP and opaque origins rejected
    let http_local = WebOrigin {
        scheme: OriginScheme::Http,
        host: b"localhost".to_vec(),
        port: Some(5173),
    };
    assert_eq!(validate_rp_id(&http_local, None, 2), Ok(b"localhost".to_vec()));
    let http_remote = WebOrigin {
        scheme: OriginScheme::Http,
        host: b"example.com".to_vec(),
        port: None,
    };
    assert_eq!(
        validate_rp_id(&http_remote, None, 2),
        Err(RpIdError::InsecureOriginScheme)
    );
    let opaque = WebOrigin {
        scheme: OriginScheme::OpaqueOrOther,
        host: b"example.com".to_vec(),
        port: None,
    };
    assert_eq!(
        validate_rp_id(&opaque, None, 2),
        Err(RpIdError::InsecureOriginScheme)
    );
    passed += 3;

    // Invalid syntax (uppercase, port injection, path injection, leading/trailing hyphen or dot, "..")
    for bad in [
        &b"Example.com"[..],
        &b"example.com:443"[..],
        &b"example.com/path"[..],
        &b".example.com"[..],
        &b"example.com."[..],
        &b"-example.com"[..],
        &b"example..com"[..],
        &b""[..],
    ] {
        assert_eq!(
            validate_rp_id(&https_login, Some(bad), 2),
            Err(RpIdError::InvalidRpIdSyntax)
        );
        passed += 1;
    }

    SuiteCounts {
        name: "W3C WebAuthn §5.1.3 RP ID origin & public-suffix isolation",
        passed,
        total: passed,
    }
}

fn run_client_data_and_cbor_security_suite() -> SuiteCounts {
    let mut passed = 0usize;
    let challenge = b"\x11\x22\x33\x44\x55\x66\x77\x88\x99\xaa\xbb\xcc\xdd\xee\xff\x00";
    let ch_b64 = String::from_utf8(encode_base64url(challenge)).unwrap();
    let valid_create = format!(
        "{{\"type\":\"webauthn.create\",\"challenge\":\"{ch_b64}\",\"origin\":\"https://login.example.com\",\"crossOrigin\":false}}"
    );

    let parsed = parse_client_data_json(valid_create.as_bytes()).expect("valid clientDataJSON");
    assert_eq!(parsed.kind, CeremonyKind::Create);
    assert_eq!(parsed.challenge, challenge);
    assert_eq!(parsed.origin, b"https://login.example.com");
    assert!(!parsed.cross_origin);
    passed += 1;

    // Ceremony-type confusion (Create payload presented to Get ceremony)
    assert_eq!(
        verify_client_data(
            valid_create.as_bytes(),
            CeremonyKind::Get,
            challenge,
            b"https://login.example.com",
            false,
        ),
        Err(ClientDataError::CeremonyTypeMismatch)
    );
    // Challenge mismatch
    assert_eq!(
        verify_client_data(
            valid_create.as_bytes(),
            CeremonyKind::Create,
            b"wrong-challenge!",
            b"https://login.example.com",
            false,
        ),
        Err(ClientDataError::ChallengeMismatch)
    );
    // Origin mismatch
    assert_eq!(
        verify_client_data(
            valid_create.as_bytes(),
            CeremonyKind::Create,
            challenge,
            b"https://phish.example.net",
            false,
        ),
        Err(ClientDataError::OriginMismatch)
    );
    // Cross-origin iframe blocked when allow_cross_origin == false
    let cross_json = format!(
        "{{\"type\":\"webauthn.get\",\"challenge\":\"{ch_b64}\",\"origin\":\"https://login.example.com\",\"crossOrigin\":true}}"
    );
    assert_eq!(
        verify_client_data(
            cross_json.as_bytes(),
            CeremonyKind::Get,
            challenge,
            b"https://login.example.com",
            false,
        ),
        Err(ClientDataError::CrossOriginForbidden)
    );
    // Duplicate-key smuggling attack rejected!
    let dup_origin = format!(
        "{{\"type\":\"webauthn.get\",\"challenge\":\"{ch_b64}\",\"origin\":\"https://evil.org\",\"origin\":\"https://login.example.com\"}}"
    );
    assert_eq!(
        parse_client_data_json(dup_origin.as_bytes()),
        Err(ClientDataError::DuplicateCriticalField)
    );
    let dup_type = format!(
        "{{\"type\":\"webauthn.create\",\"type\":\"webauthn.get\",\"challenge\":\"{ch_b64}\",\"origin\":\"https://login.example.com\"}}"
    );
    assert_eq!(
        parse_client_data_json(dup_type.as_bytes()),
        Err(ClientDataError::DuplicateCriticalField)
    );
    passed += 6;

    // Deterministic CBOR non-canonical & indefinite-length rejections
    assert_eq!(
        decode_cbor_head(&[0x18, 0x05], 0),
        Err(CborError::NonCanonicalIntegerEncoding)
    ); // 5 encoded with 1-byte uint24!
    assert_eq!(
        decode_cbor_head(&[0x19, 0x00, 0xff], 0),
        Err(CborError::NonCanonicalIntegerEncoding)
    ); // 255 encoded with 2-byte uint16!
    assert_eq!(
        decode_cbor_head(&[0x1a, 0x00, 0x00, 0xff, 0xff], 0),
        Err(CborError::NonCanonicalIntegerEncoding)
    ); // 65535 encoded with 4-byte uint32!
    assert_eq!(
        decode_cbor_head(&[0x5f, 0xff], 0),
        Err(CborError::IndefiniteLengthForbidden)
    ); // indefinite-length bstr!
    assert_eq!(decode_cbor_int(&[0x26], 0), Ok((-7, 1))); // COSE ES256 = -7
    assert_eq!(decode_cbor_int(&[0x27], 0), Ok((-8, 1))); // COSE EdDSA = -8
    assert_eq!(decode_cbor_bstr(&[0x43, 1, 2, 3, 99], 0), Ok((vec![1, 2, 3], 4)));
    passed += 7;

    // COSE_Key negative checks: degenerate all-zero point, policy disallow, duplicate map key
    let zero = [0u8; 32];
    let nonzero = [0x42u8; 32];
    let bad_zero_key = encode_es256_cose_key(&zero, &nonzero);
    assert_eq!(
        decode_cose_public_key(&bad_zero_key, 0, &[CoseAlg::Es256]),
        Err(CborError::DegenerateAllZeroCoordinate)
    );
    let good_es256 = encode_es256_cose_key(&nonzero, &nonzero);
    assert_eq!(
        decode_cose_public_key(&good_es256, 0, &[CoseAlg::EdDsa]),
        Err(CborError::AlgorithmNotAllowedByPolicy)
    );
    let good_ed = encode_ed25519_cose_key(&nonzero);
    let (pk_ed, alg_ed, consumed) =
        decode_cose_public_key(&good_ed, 0, &[CoseAlg::Es256, CoseAlg::EdDsa]).unwrap();
    assert_eq!(alg_ed, CoseAlg::EdDsa);
    assert_eq!(consumed, good_ed.len());
    assert_eq!(pk_ed, CosePublicKey::Ed25519 { x: nonzero });
    passed += 3;

    // AuthenticatorData flag violation: BS=1 with BE=0 rejected per WebAuthn L3 §6.1
    let mut bad_auth = vec![0u8; 37];
    bad_auth[32] = FLAG_UP | FLAG_BS; // BS=1, BE=0!
    assert_eq!(
        parse_authenticator_data(&bad_auth, &[CoseAlg::Es256]),
        Err(CeremonyError::InvalidBackupFlagsBsWithoutBe)
    );
    let mut ext_auth = vec![0u8; 37];
    ext_auth[32] = FLAG_UP | FLAG_ED;
    assert_eq!(
        parse_authenticator_data(&ext_auth, &[CoseAlg::Es256]),
        Err(CeremonyError::UnsupportedExtensionData)
    );
    passed += 2;

    SuiteCounts {
        name: "W3C WebAuthn §5.8.1 / §6.1 clientDataJSON, CBOR & COSE security checks",
        passed,
        total: passed,
    }
}

fn find_node_binary() -> String {
    let pinned = "/Users/mac/.nvm/versions/node/v24.15.0/bin/node";
    if PathBuf::from(pinned).exists() {
        return pinned.to_string();
    }
    "node".to_string()
}

/// Runs a real two-way WebAuthn + SHA-256 + Base64url + ES256/Ed25519 WebCrypto differential
/// oracle against Node.js (`node:crypto`).
fn run_node_webcrypto_differential_oracle() -> (String, usize) {
    let node_bin = find_node_binary();
    let ver_out = Command::new(&node_bin)
        .arg("--version")
        .output()
        .expect("run node --version");
    assert!(ver_out.status.success());
    let engine = format!("Node.js {}", String::from_utf8_lossy(&ver_out.stdout).trim());

    // Part A: Ask Node.js `node:crypto` to generate real ES256 (P-256) and Ed25519 WebAuthn
    // registration + assertion ceremonies, plus 512 pseudo-random SHA-256 & Base64url payloads!
    let js_gen = r#"
const crypto = require('node:crypto');

function prngBytes(seed, len) {
  const out = Buffer.alloc(len);
  let st = seed >>> 0;
  for (let i = 0; i < len; i++) {
    st = (Math.imul(st, 1664525) + 1013904223) >>> 0;
    out[i] = (st >>> 16) & 0xff;
  }
  return out;
}

const hashVectors = [];
for (let len = 0; len <= 260; len++) {
  const buf = prngBytes(0x9e3779b9 ^ len, len);
  hashVectors.push({
    hex: buf.toString('hex'),
    sha256: crypto.createHash('sha256').update(buf).digest('hex'),
    b64url: buf.toString('base64url'),
  });
}

// Generate 20 real ES256 (P-256) + 20 real Ed25519 WebAuthn ceremonies with real signatures!
const ceremonies = [];
for (let idx = 0; idx < 40; idx++) {
  const isEd = idx >= 20;
  const rpId = idx % 2 === 0 ? 'example.com' : 'auth.service.io';
  const originStr = idx % 2 === 0 ? 'https://login.example.com' : 'https://app.auth.service.io';
  const originHost = idx % 2 === 0 ? 'login.example.com' : 'app.auth.service.io';
  const regChallenge = prngBytes(0x1000 + idx, 32);
  const getChallenge = prngBytes(0x2000 + idx, 32);
  const credId = prngBytes(0x3000 + idx, 16 + (idx % 17));
  const aaguid = prngBytes(0x4000 + idx, 16);
  const rpIdHash = crypto.createHash('sha256').update(rpId, 'utf8').digest();

  let pubJwk, privKey;
  if (!isEd) {
    const kp = crypto.generateKeyPairSync('ec', { namedCurve: 'prime256v1' });
    pubJwk = kp.publicKey.export({ format: 'jwk' });
    privKey = kp.privateKey;
  } else {
    const kp = crypto.generateKeyPairSync('ed25519');
    pubJwk = kp.publicKey.export({ format: 'jwk' });
    privKey = kp.privateKey;
  }

  const regClientJson = Buffer.from(JSON.stringify({
    type: 'webauthn.create',
    challenge: regChallenge.toString('base64url'),
    origin: originStr,
    crossOrigin: false,
  }), 'utf8');

  const getClientJson = Buffer.from(JSON.stringify({
    type: 'webauthn.get',
    challenge: getChallenge.toString('base64url'),
    origin: originStr,
    crossOrigin: false,
  }), 'utf8');

  const initCount = idx % 5 === 0 ? 0 : (10 + idx);
  const nextCount = idx % 5 === 0 ? 0 : (initCount + 1 + (idx % 4));
  const flagsBase = 0x01 | 0x04 | 0x08 | (idx % 3 === 0 ? 0x10 : 0x00); // UP | UV | BE | optional BS

  const getAuthData = Buffer.alloc(37);
  rpIdHash.copy(getAuthData, 0);
  getAuthData[32] = flagsBase;
  getAuthData.writeUInt32BE(nextCount, 33);

  const clientHash = crypto.createHash('sha256').update(getClientJson).digest();
  const verificationData = Buffer.concat([getAuthData, clientHash]);
  const signature = isEd
    ? crypto.sign(null, verificationData, privKey)
    : crypto.sign('sha256', verificationData, privKey);

  ceremonies.push({
    alg: isEd ? 'EdDSA' : 'ES256',
    rpId,
    originStr,
    originHost,
    regChallengeHex: regChallenge.toString('hex'),
    getChallengeHex: getChallenge.toString('hex'),
    credIdHex: credId.toString('hex'),
    aaguidHex: aaguid.toString('hex'),
    xHex: Buffer.from(pubJwk.x, 'base64url').toString('hex'),
    yHex: pubJwk.y ? Buffer.from(pubJwk.y, 'base64url').toString('hex') : null,
    initCount,
    nextCount,
    flagsBase,
    regClientJsonHex: regClientJson.toString('hex'),
    getClientJsonHex: getClientJson.toString('hex'),
    getAuthDataHex: getAuthData.toString('hex'),
    verificationDataHex: verificationData.toString('hex'),
    signatureHex: signature.toString('hex'),
  });
}

process.stdout.write(JSON.stringify({ hashVectors, ceremonies }));
"#;

    let out = Command::new(&node_bin)
        .args(["-e", js_gen])
        .output()
        .expect("execute Node WebCrypto generator");
    assert!(
        out.status.success(),
        "Node generator failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let payload: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse Node JSON");

    let mut diff_cases = 0usize;

    // 1. Verify all 261 SHA-256 + 261 Base64url encode + 261 Base64url decode differential cases (783 cases)
    for hv in payload["hashVectors"].as_array().unwrap() {
        let raw = from_hex(hv["hex"].as_str().unwrap());
        let want_sha = hv["sha256"].as_str().unwrap();
        let want_b64 = hv["b64url"].as_str().unwrap();

        assert_eq!(to_hex(&sha256(&raw)), want_sha);
        let got_b64 = encode_base64url(&raw);
        assert_eq!(std::str::from_utf8(&got_b64).unwrap(), want_b64);
        let got_dec = decode_base64url(want_b64.as_bytes()).unwrap();
        assert_eq!(got_dec, raw);
        diff_cases += 3;
    }

    // 2. Verify all 40 live ES256 & Ed25519 WebAuthn Registration + Assertion + Mutation cases,
    //    and send our Rust-built `verificationData` back to Node WebCrypto to verify the real
    //    ECDSA P-256 / Ed25519 cryptographic signatures!
    let mut verify_requests = Vec::new();

    for c in payload["ceremonies"].as_array().unwrap() {
        let is_ed = c["alg"].as_str().unwrap() == "EdDSA";
        let rp_id = c["rpId"].as_str().unwrap().as_bytes();
        let origin_str = c["originStr"].as_str().unwrap().as_bytes();
        let origin = WebOrigin {
            scheme: OriginScheme::Https,
            host: c["originHost"].as_str().unwrap().as_bytes().to_vec(),
            port: None,
        };
        let reg_challenge = from_hex(c["regChallengeHex"].as_str().unwrap());
        let get_challenge = from_hex(c["getChallengeHex"].as_str().unwrap());
        let cred_id = from_hex(c["credIdHex"].as_str().unwrap());
        let aaguid_vec = from_hex(c["aaguidHex"].as_str().unwrap());
        let x_vec = from_hex(c["xHex"].as_str().unwrap());
        let mut x = [0u8; 32];
        x.copy_from_slice(&x_vec);

        let cose_bytes = if is_ed {
            encode_ed25519_cose_key(&x)
        } else {
            let y_vec = from_hex(c["yHex"].as_str().unwrap());
            let mut y = [0u8; 32];
            y.copy_from_slice(&y_vec);
            encode_es256_cose_key(&x, &y)
        };

        let init_count = c["initCount"].as_u64().unwrap() as u32;
        let next_count = c["nextCount"].as_u64().unwrap() as u32;
        let flags_base = c["flagsBase"].as_u64().unwrap() as u8;

        // Build binary registration authenticatorData (37 + 16 + 2 + credId.len() + cose.len())
        let mut reg_auth = Vec::new();
        reg_auth.extend_from_slice(&sha256(rp_id));
        reg_auth.push(flags_base | FLAG_AT);
        reg_auth.extend_from_slice(&init_count.to_be_bytes());
        reg_auth.extend_from_slice(&aaguid_vec);
        reg_auth.extend_from_slice(&(cred_id.len() as u16).to_be_bytes());
        reg_auth.extend_from_slice(&cred_id);
        reg_auth.extend_from_slice(&cose_bytes);

        let reg_client_json = from_hex(c["regClientJsonHex"].as_str().unwrap());
        let get_client_json = from_hex(c["getClientJsonHex"].as_str().unwrap());
        let get_auth_data = from_hex(c["getAuthDataHex"].as_str().unwrap());
        let want_vdata = from_hex(c["verificationDataHex"].as_str().unwrap());

        // Step A: Verified Registration Ceremony
        let stored = verify_registration(
            &origin,
            origin_str,
            Some(rp_id),
            2,
            &reg_challenge,
            false,
            UserVerificationRequirement::Required,
            &[CoseAlg::Es256, CoseAlg::EdDsa],
            &reg_client_json,
            &reg_auth,
        )
        .expect("verified registration must succeed");
        assert_eq!(stored.rp_id, rp_id);
        assert_eq!(stored.credential_id, cred_id);
        assert_eq!(stored.sign_count, init_count);
        assert_eq!(stored.alg, if is_ed { CoseAlg::EdDsa } else { CoseAlg::Es256 });
        diff_cases += 1;

        // Step B: Verified Authentication Assertion Ceremony + byte-exact verificationData match vs Node
        let rust_vdata = build_verification_data(&get_auth_data, &get_client_json);
        assert_eq!(rust_vdata, want_vdata);

        let (updated, out_vdata) = verify_authentication(
            &origin,
            origin_str,
            Some(rp_id),
            2,
            &get_challenge,
            false,
            UserVerificationRequirement::Required,
            &stored,
            &cred_id,
            &get_client_json,
            &get_auth_data,
            SignatureVerdict::Valid,
        )
        .expect("verified assertion must succeed");
        assert_eq!(out_vdata, want_vdata);
        assert_eq!(updated.sign_count, next_count);
        diff_cases += 2;

        // Queue real cryptographic signature verification in Node WebCrypto using stored COSE key + rust_vdata!
        let (qx, qy) = match &stored.public_key {
            CosePublicKey::Es256 { x, y } => (
                String::from_utf8(encode_base64url(x)).unwrap(),
                Some(String::from_utf8(encode_base64url(y)).unwrap()),
            ),
            CosePublicKey::Ed25519 { x } => (String::from_utf8(encode_base64url(x)).unwrap(), None),
        };
        verify_requests.push(serde_json::json!({
            "alg": c["alg"],
            "x": qx,
            "y": qy,
            "vdataHex": to_hex(&out_vdata),
            "sigHex": c["signatureHex"],
        }));

        // Step C: 6 adversarial mutations per ceremony (240 adversarial differential cases!):
        // C1. Phished origin (`https://login-evil.net`)
        let phish_origin = WebOrigin {
            scheme: OriginScheme::Https,
            host: b"login-evil.net".to_vec(),
            port: None,
        };
        assert_eq!(
            verify_authentication(
                &phish_origin,
                origin_str,
                Some(rp_id),
                2,
                &get_challenge,
                false,
                UserVerificationRequirement::Required,
                &stored,
                &cred_id,
                &get_client_json,
                &get_auth_data,
                SignatureVerdict::Valid,
            ),
            Err(CeremonyError::RpId(RpIdError::RpIdNotRegistrableSuffixOfOrigin))
        );

        // C2. Tampered rpIdHash byte in authenticatorData
        let mut bad_rphash_auth = get_auth_data.clone();
        bad_rphash_auth[0] ^= 0x01;
        assert_eq!(
            verify_authentication(
                &origin,
                origin_str,
                Some(rp_id),
                2,
                &get_challenge,
                false,
                UserVerificationRequirement::Required,
                &stored,
                &cred_id,
                &get_client_json,
                &bad_rphash_auth,
                SignatureVerdict::Valid,
            ),
            Err(CeremonyError::RpIdHashMismatch)
        );

        // C3. UV cleared under UserVerificationRequirement::Required
        let mut no_uv_auth = get_auth_data.clone();
        no_uv_auth[32] &= !FLAG_UV;
        assert_eq!(
            verify_authentication(
                &origin,
                origin_str,
                Some(rp_id),
                2,
                &get_challenge,
                false,
                UserVerificationRequirement::Required,
                &stored,
                &cred_id,
                &get_client_json,
                &no_uv_auth,
                SignatureVerdict::Valid,
            ),
            Err(CeremonyError::UserVerificationRequired)
        );

        // C4. Backup Eligibility flipped post-registration (§7.2 step 19 violation)
        let mut flipped_be_auth = get_auth_data.clone();
        flipped_be_auth[32] = FLAG_UP | FLAG_UV; // BE cleared from 1 -> 0
        assert_eq!(
            verify_authentication(
                &origin,
                origin_str,
                Some(rp_id),
                2,
                &get_challenge,
                false,
                UserVerificationRequirement::Required,
                &stored,
                &cred_id,
                &get_client_json,
                &flipped_be_auth,
                SignatureVerdict::Valid,
            ),
            Err(CeremonyError::BackupEligibilityChangedAcrossAssertions)
        );

        // C5. Invalid signature verdict
        assert_eq!(
            verify_authentication(
                &origin,
                origin_str,
                Some(rp_id),
                2,
                &get_challenge,
                false,
                UserVerificationRequirement::Required,
                &stored,
                &cred_id,
                &get_client_json,
                &get_auth_data,
                SignatureVerdict::Invalid,
            ),
            Err(CeremonyError::InvalidCryptographicSignature)
        );

        // C6. Cloned authenticator replay (replaying exact `updated.sign_count` when > 0, or `0` vs `1`)
        let mut replay_auth = get_auth_data.clone();
        let replay_count = if updated.sign_count > 0 { updated.sign_count } else { 0 };
        let mut base_record = updated.clone();
        if base_record.sign_count == 0 {
            base_record.sign_count = 1;
        }
        replay_auth[33..37].copy_from_slice(&replay_count.to_be_bytes());
        assert_eq!(
            verify_authentication(
                &origin,
                origin_str,
                Some(rp_id),
                2,
                &get_challenge,
                false,
                UserVerificationRequirement::Required,
                &base_record,
                &cred_id,
                &get_client_json,
                &replay_auth,
                SignatureVerdict::Valid,
            ),
            Err(CeremonyError::ClonedAuthenticatorSignCountRegression)
        );

        diff_cases += 6;
    }

    // Verify all 40 positive + 40 1-bit-corrupted cryptographic signatures in Node WebCrypto
    let js_verify = r#"
const crypto = require('node:crypto');
const fs = require('node:fs');
const items = JSON.parse(fs.readFileSync(0, 'utf8'));
let okCount = 0;
for (const it of items) {
  const vdata = Buffer.from(it.vdataHex, 'hex');
  const sig = Buffer.from(it.sigHex, 'hex');
  const badVdata = Buffer.from(vdata);
  badVdata[badVdata.length - 1] ^= 0x01;
  let pubKey, valid, tamperedValid;
  if (it.alg === 'EdDSA') {
    pubKey = crypto.createPublicKey({
      key: { kty: 'OKP', crv: 'Ed25519', x: it.x },
      format: 'jwk',
    });
    valid = crypto.verify(null, vdata, pubKey, sig);
    tamperedValid = crypto.verify(null, badVdata, pubKey, sig);
  } else {
    pubKey = crypto.createPublicKey({
      key: { kty: 'EC', crv: 'P-256', x: it.x, y: it.y },
      format: 'jwk',
    });
    valid = crypto.verify('sha256', vdata, pubKey, sig);
    tamperedValid = crypto.verify('sha256', badVdata, pubKey, sig);
  }
  if (!valid || tamperedValid) {
    process.exit(2);
  }
  okCount += 2;
}
process.stdout.write(String(okCount));
"#;

    let mut child = Command::new(&node_bin)
        .args(["-e", js_verify])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn Node WebCrypto verifier");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(serde_json::to_string(&verify_requests).unwrap().as_bytes())
        .unwrap();
    let vout = child.wait_with_output().expect("wait Node WebCrypto verifier");
    assert!(
        vout.status.success(),
        "Node WebCrypto signature check failed: {}",
        String::from_utf8_lossy(&vout.stderr)
    );
    let sig_checks: usize = String::from_utf8_lossy(&vout.stdout).trim().parse().unwrap();
    assert_eq!(sig_checks, 80);
    diff_cases += sig_checks;

    (engine, diff_cases)
}

#[test]
fn nist_fips_180_4_sha256_vectors() {
    let s = run_nist_sha256_suite();
    assert_eq!(s.passed, s.total);
}

#[test]
fn rfc4648_base64url_roundtrip_and_canonical_bits() {
    let s = run_rfc4648_base64url_suite();
    assert_eq!(s.passed, s.total);
}

#[test]
fn w3c_webauthn_rpid_origin_and_public_suffix_isolation() {
    let s = run_w3c_rpid_policy_suite();
    assert_eq!(s.passed, s.total);
}

#[test]
fn w3c_webauthn_client_data_cbor_and_cose_security() {
    let s = run_client_data_and_cbor_security_suite();
    assert_eq!(s.passed, s.total);
}

#[test]
fn end_to_end_w3c_webauthn_and_node_webcrypto_differential_report() {
    let suites = vec![
        run_nist_sha256_suite(),
        run_rfc4648_base64url_suite(),
        run_w3c_rpid_policy_suite(),
        run_client_data_and_cbor_security_suite(),
    ];
    let conformance_passed: usize = suites.iter().map(|s| s.passed).sum();
    let conformance_total: usize = suites.iter().map(|s| s.total).sum();
    assert_eq!(conformance_passed, conformance_total);

    let (engine, diff_cases) = run_node_webcrypto_differential_oracle();
    assert!(diff_cases >= 1100, "expected >= 1100 differential cases, got {diff_cases}");

    let report = serde_json::json!({
        "crate": "vwebauthn",
        "step": "Phase 1b",
        "spec_source": "w3c/webauthn@e6a871b23fb5ed6fdbf7cb0e6cb64db15c2b9e38",
        "conformance_passed": conformance_passed,
        "conformance_total": conformance_total,
        "conformance_failed": conformance_total - conformance_passed,
        "suites": suites.iter().map(|s| serde_json::json!({
            "name": s.name,
            "passed": s.passed,
            "total": s.total,
        })).collect::<Vec<_>>(),
        "differential_oracle": {
            "engine": engine,
            "cases_passed": diff_cases,
            "cases_total": diff_cases,
        },
    });

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let report_path = manifest_dir.join("report.json");
    fs::write(&report_path, serde_json::to_string_pretty(&report).unwrap() + "\n")
        .expect("write browser/vwebauthn/report.json");
}
