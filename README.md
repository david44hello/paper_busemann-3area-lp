# Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area in Lp, 1.4275 ≤ p ≤ 3.6

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/JLVEL.OQGRZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25551211  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25012861  
**Preprint (Hexagon):** https://hexagonmath.org/2612.00934

[Read the paper](paper/Goel_Busemann_3Area_Lp_v3.pdf) · [LaTeX source](paper/Goel_Busemann_3Area_Lp_v3.tex)

## Abstract

Busemann's convex extension conjecture (1949; Busemann–Petty Problem 10, 1956) asks whether the k-dimensional Busemann–Hausdorff area density of every d-dimensional normed space extends from simple k-vectors to a norm on the k-th exterior power. Lines, two-planes, and hyperplanes are settled, whereas intermediate dimensions 3 ≤ k ≤ d−2 remain open in general. We prove global convex extension for three-dimensional area in every L_p space (d ≥ 4, including infinite-dimensional L_p) with 1.4275 ≤ p ≤ 3.6000, alongside large-tilt bounds on [1.25, 1.435] and [4, 6] and general Banach-space support theorems, second-variation polyconvexity upgrades, and constructive spectral floors separating positive semidefiniteness, polyconvexity, and rank-one convexity.

## Contents

- `paper/Goel_Busemann_3Area_Lp_v3.pdf` — preprint PDF (`v3`, 38 pages).
- `paper/Goel_Busemann_3Area_Lp_v3.tex` — LaTeX source (`v3`).
- `arb_verifiers/` — 18-file 128-bit FLINT/Arb verification supplement (`SHA256SUMS` inside `arb_verifiers/`).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_busemann-3area-lp/tree/v2.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000018&version=1 ). The one checked statement (for the one quadratic form with coefficients 20, −6, 16, and 37 in Part 3 of Theorem 5.6: the exact best lower bounds after correction by minors and on matrices of rank one, and that the second is larger) is proved unconditionally using only Lean's three standard axioms. The geometric origin of this form, the classification by symmetry, and the results on convex extension are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in the files of the folder at tag `v2.02`.

## Rights

All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.02` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (51 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:49:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:13:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
