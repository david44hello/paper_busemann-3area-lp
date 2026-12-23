# Cryptographic Timestamp Proof — paper_busemann-3area-lp (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_busemann-3area-lp (v3)`
- **Proof Package Generated:** `2026-12-23 04:13:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e8afb8cfa696788bbe7dfb287a4f8833b2aac2662702a67fe26a49458838a993`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:13:20 UTC** (signed by DigiCert, serial `0x6A20F213D909830159E85B1A718165D6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Busemann_3Area_Lp_v3_frozen.pdf` | 1,179,615 | `3eae026a6ab7d948e6ef6f69d5492442e50eb64e9b92fd8d653cc6ead1c07413` |
| `Goel_Busemann_3Area_Lp_v3.tex` | 267,140 | `fba4406cfd9eaee5273dbc70183b184cc9ec68babcc6c3851b0a77670b6cb5f2` |
| `Goel_Busemann_3Area_Lp_v3_source.zip` | 85,743 | `3c4559847b0470b903d73877a6caafc09fe377f15092853f1ba683c55648371b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e8afb8cfa696788bbe7dfb287a4f8833b2aac2662702a67fe26a49458838a993`) at **`2026-12-23 04:13:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Busemann_3Area_Lp_v3_frozen.pdf.tsr` certifies `Goel_Busemann_3Area_Lp_v3_frozen.pdf` (SHA-256 `3eae026a6ab7d948e6ef6f69d5492442e50eb64e9b92fd8d653cc6ead1c07413`) at **`2026-12-23 04:13:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e8afb8cfa696788bbe7dfb287a4f8833b2aac2662702a67fe26a49458838a993`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Busemann_3Area_Lp_v3_frozen.pdf.ots` certifies `Goel_Busemann_3Area_Lp_v3_frozen.pdf` (SHA-256 `3eae026a6ab7d948e6ef6f69d5492442e50eb64e9b92fd8d653cc6ead1c07413`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551211
- **GitHub:** https://github.com/david44hello/paper_busemann-3area-lp/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551211`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_busemann-3area-lp/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_busemann-3area-lp`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Busemann_3Area_Lp_v3_frozen.pdf` and `Goel_Busemann_3Area_Lp_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
