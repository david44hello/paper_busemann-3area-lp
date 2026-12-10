# Lean 4 Formalization (`Busemann`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization of the exact algebraic, geometric, spectral, and
analytic cores of *"Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional
Area in $L_p$, $1.4275 \le p \le 3.6$"* (Dave Goel, v1.01, 37 pp.; Zenodo Concept DOI
`10.5281/zenodo.25012861`, v1.01 DOI `10.5281/zenodo.25012862`, Hexagon `2612.00934`).

## Scope

- **Ten standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 231-line pure Mathlib challenge, zero external
  hypotheses, zero custom postulates, zero Arb imports):
  1. `Busemann.Spherical.round_integral_three_cones` — **Theorem 5.7(1)** (round-sphere `B_2^3`
     integral Hessian recovery, vanishing gauge moments, `-1/12 < [15.6211, 15.6213] < 65/4`).
  2. `Busemann.sphere_choi_certificate` — **Theorem 5.7(1) proof** (exact `19/13` Choi certificate).
  3. `Busemann.rational_three_cone_separation` — **Theorem 5.7(1)–(2)** (sphere & limiting tetrakis
     form `-63/32 < [50.1337, 50.1339] < 4825/96`).
  4. `Busemann.pyritohedron_exact_gap` — **Theorem 5.6(3)** (exact pyritohedron gap
     `(110 - 2√1261)/3 < 528/37`).
  5. `Busemann.Spherical.choi_parity_block_floor` — **Theorem 5.1(1) & Appendix B.2** (exact `3 × 3`
     parity-block Gram matrices with denominators `3465` and `221 * 3465`, strict factor `13`).
  6. `Busemann.strict_frame_calibration` — **Theorem 2.4(1)** (strict determinant calibration for
     every injective frame leaving a 1-complemented finite-dimensional slice of a strictly convex
     real Banach space).
  7. `Busemann.hilbert_global_support` — **Theorem 2.4(1)** (Hilbert orthogonal-projection
     specialization).
  8. `Busemann.coordinate_Lp_graph_support` — **Theorem 2.4** (strict coordinate `L_p` graph volume
     support for all `p > 0`).
  9. `Busemann.product_face_tilt_rigidity` — **Theorem 4.6** (convexity + open-face flatness force
     constant transverse Fréchet derivative).
  10. `Busemann.cross_polytope_ridge_floor` — **Theorem 4.8** (Walsh-diagonalized cross-polytope
      ridge floor across all dimensions `k`).
- **Companion proof library (`28` modules under `Busemann/`, `29` library modules including root
  `Busemann.lean`, `30` zero-sorry proof modules with `RegistrySolution.lean`, 100% unconditional on
  `[propext, Classical.choice, Quot.sound]`):**
  - Also proves unconditionally `singular_schur_energy` & `shear_second_variation` (Theorem 3.1
    core), `laguerre_parity_spectrum` & `tensor_laguerre_modes` (Theorem 3.3(1) polynomial core),
    and `tilt_minimum`, `core_variance_margins`, `subquadratic_tilt_tail` (Appendix A.2 analytic
    tail core).
- **Not formalized in Lean:** Theorem 2.1 (global 3-area convex extension in `L_p` across
  `1.4275 ≤ p ≤ 3.6000` and its 128-bit FLINT/Arb supplement), Theorems 2.2–2.3, 2.5–2.6, ambient
  norm realizations on `ℝ^6`, Theorems 3.2, 3.3(2), 3.6, 3.8, 4.1–4.5, 4.7, 4.9–4.15, full Sobolev
  Choi floor in Theorem 5.1, Theorems 5.2–5.5, and Theorem 5.6(1)–(2).

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 10 targets
bash scripts/kernel_replay.sh  # replays all olean modules & export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
