# Three-Cone Choi Separation, Banach Determinant Calibration, and Spectral Cores for Busemann's (1949) Convex Extension Problem — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.01 (December 9, 2026)  
**Paper:** *Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area in $L_p$, $1.4275 \le p \le 3.6$* (37 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25012861 (v1.01: https://doi.org/10.5281/zenodo.25012862)  
**Hexagon:** https://hexagonmath.org/2612.00934

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the exact algebraic,
geometric, spectral, and analytic core results of the paper — built across `28` modules under
`lean/Busemann/` (`29` library modules including root `lean/Busemann.lean`, `30` zero-sorry proof
modules with `lean/RegistrySolution.lean`):

- **Ten standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 231
  lines, pure Mathlib, zero external hypotheses, zero Arb imports, 10 deliberate statement-side
  `sorry` placeholders):**
  1. **`Busemann.Spherical.round_integral_three_cones`** (**Theorem 5.7(1)**): derives the
     tangent-gradient energy of the printed polynomial tilt on `S^2`, proves all nine gauge
     moments vanish, recovers `sphereForm`, and certifies `-1/12 < [15.6211, 15.6213] < 65/4`.
  2. **`Busemann.sphere_choi_certificate`** (**Theorem 5.7(1) proof**): exact rational `19/13`
     Choi sum-of-squares certificate proving rank-one floor `≥ 65/4`.
  3. **`Busemann.rational_three_cone_separation`** (**Theorem 5.7(1)–(2)**): simultaneous
     three-cone separation for `sphereForm` and the limiting tetrakis hexahedron form
     `tetrakisForm` (`-63/32 < [50.1337, 50.1339] < 4825/96`).
  4. **`Busemann.pyritohedron_exact_gap`** (**Theorem 5.6(3)**): exact sharp-corner pyritohedron
     Terpstra–Choi gap `(110 - 2√1261)/3 < 528/37`.
  5. **`Busemann.Spherical.choi_parity_block_floor`** (**Theorem 5.1(1) & Appendix B.2**): exact
     `3 × 3` symmetric Choi parity-block Gram matrices (denominators `3465` and `221 * 3465`) from
     `S^2` integrals and strict factor `13` bound.
  6. **`Busemann.strict_frame_calibration`** (**Theorem 2.4(1)**): strict determinant calibration
     `|det(P ∘ L)| < frameDensity μ L` for every injective competing frame leaving a 1-complemented
     finite-dimensional slice of a strictly convex real Banach space.
  7. **`Busemann.hilbert_global_support`** (**Theorem 2.4(1)**): Hilbert orthogonal-projection
     specialization.
  8. **`Busemann.coordinate_Lp_graph_support`** (**Theorem 2.4**): strict coordinate `L_p` graph
     unit-ball volume drop for every real `p > 0` and nonzero linear map `T`.
  9. **`Busemann.product_face_tilt_rigidity`** (**Theorem 4.6**): convexity and flatness on an open
     face force constant transverse Fréchet derivative.
  10. **`Busemann.cross_polytope_ridge_floor`** (**Theorem 4.8**): Walsh-diagonalized global
      cross-polytope ridge floor across all dimensions `k`.

- **Unconditional companion library (`lean/Busemann/`, 28 modules + root `Busemann.lean`):**
  - Also proves unconditionally the **Theorem 3.1** singular Schur energy and arbitrary-dimension
    shear second-variation identities (`Gauge.lean`), **Theorem 3.3(1)** monic generalized Laguerre
    polynomial bases, weighted ODE eigenvalues, and multi-index `L^2` orthogonality
    (`Laguerre.lean`, `ParityModes.lean`, `Orthogonality.lean`, `TensorModes.lean`), and the
    **Appendix A.2** anisotropy tilt minimization and subquadratic tail inequality (`Tilt.lean`,
    `TiltTail.lean`).

All `28` modules under `lean/Busemann/`, root `lean/Busemann.lean`, and `lean/RegistrySolution.lean`
(`30` zero-sorry proof modules total) build with **zero `sorry`, zero custom Lean axioms, zero
external hypotheses, zero `native_decide`, and zero Arb imports**, depending strictly on Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean`
is statement-side Comparator scaffolding containing ten deliberate `sorry` placeholders.

**Not formalized in Lean:** **Theorem 2.1** (global 3-area convex extension in `L_p` across
`1.4275 ≤ p ≤ 3.6000` and its 18-file 128-bit FLINT/Arb outward-rounded verification supplement;
neither replayed nor imported into Lean), **Theorems 2.2–2.3, 2.5–2.6**, smooth/polytopal ambient
norm realizations on `ℝ^6`, **Theorems 3.2, 3.3(2), 3.6, 3.8**, **Theorems 4.1–4.5, 4.7,
4.9–4.15**, the full Sobolev Choi floor in **Theorem 5.1**, **Theorems 5.2–5.5**, and **Theorem
5.6(1)–(2)** are NOT formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Busemann/`), standalone Palomar challenge and solution
  (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`,
  `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`,
  `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
