# Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area in Lp, 1.4275 ≤ p ≤ 3.6

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; mathematics unchanged, Palomar registry and Lean 4 formalization links added)  
**Preprint (Hexagon Math):** [hexagonmath.org/2612.00934](https://hexagonmath.org/2612.00934)  
**Preprint (Zenodo Concept DOI — latest version):** [10.5281/zenodo.25012861](https://doi.org/10.5281/zenodo.25012861) (v1: [10.5281/zenodo.25012862](https://doi.org/10.5281/zenodo.25012862))  
**Palomar Registry:** [`PALOMAR-2026-12-14-000018`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000018&version=1)  
**Lean 4 Formalization:** [`v2.02`](https://github.com/david44hello/paper_busemann-3area-lp/tree/v2.02)

[v2 Preprint PDF](paper/Goel_Busemann_3Area_Lp_v2.pdf) · [v2 LaTeX source](paper/Goel_Busemann_3Area_Lp_v2.tex)

## Abstract

Busemann's convex extension conjecture (1949; Busemann–Petty Problem 10, 1956) asks whether the k-dimensional Busemann–Hausdorff area density of every d-dimensional normed space extends from simple k-vectors to a norm on the k-th exterior power. Lines, two-planes, and hyperplanes are settled, whereas intermediate dimensions 3 ≤ k ≤ d−2 remain open in general. We prove global convex extension for three-dimensional area in every L_p space (d ≥ 4, including infinite-dimensional L_p) with 1.4275 ≤ p ≤ 3.6000, alongside large-tilt bounds on [1.25, 1.435] and [4, 6] and general Banach-space support theorems, second-variation polyconvexity upgrades, and constructive spectral floors separating positive semidefiniteness, polyconvexity, and rank-one convexity. Parts of the results are verified in Lean.

## Contents

- `paper/Goel_Busemann_3Area_Lp_v2.pdf` — Version `v2` preprint PDF (38 pages, US Letter).
- `paper/Goel_Busemann_3Area_Lp_v2.tex` — Complete standalone comment-free LaTeX source for version `v2`.
- `arb_verifiers/` — 18-file 128-bit FLINT/Arb verification supplement (`SHA256SUMS` inside `arb_verifiers/`).
- Lean 4 formalization preserved verbatim at tag [`v2.02`](https://github.com/david44hello/paper_busemann-3area-lp/tree/v2.02) (registered at [`PALOMAR-2026-12-14-000018`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000018&version=1)).

## Rights

All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.02` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (51 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:49:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
