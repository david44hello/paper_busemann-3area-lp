# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.01`
manuscript (*Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area in
$L_p$, $1.4275 \le p \le 3.6$*, Dave Goel, December 9, 2026, 37 pp.), and how the release is
verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All ten declarations in `comparator.json` are **100% unconditional** and depend strictly on
Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Busemann.Spherical.round_integral_three_cones`** (**Theorem 5.7(1)**, `thm:three-cone`,
   lines `1629–1636`, proved in `Busemann/SphereEnergy.lean`):
   - Starts directly from the printed polynomial tilt `tilt` on `S^2`, proves all nine gauge
     moments vanish (`mean (fun x => tilt x i * x j) = 0`), integrates the tangent-gradient energy
     in cylindrical `(t, θ)` coordinates to recover `roundHessian X = sphereForm X`, and verifies
     simultaneous three-cone separation: normalized axis value `-1/12 < 0`, optimal calibrated
     floor in `[15.6211, 15.6213]`, and rank-one floor `>= 65/4 = 16.25`.

2. **`Busemann.sphere_choi_certificate`** (**Theorem 5.7(1) proof**, lines `1651`, proved in
   `Busemann/ThreeCone.lean`):
   - Proves the exact rational `19/13` Choi sum-of-squares identity decomposing
     `sphereForm (outer u v) - (65/4) * frobeniusSq (outer u v)` into nonnegative terms.

3. **`Busemann.rational_three_cone_separation`** (**Theorem 5.7(1)–(2)**, lines `1629–1658`,
   proved in `Busemann/ThreeCone.lean`):
   - Certifies simultaneous three-cone separation on both `sphereForm` and the limiting tetrakis
     hexahedron form `tetrakisForm`: normalized axis value `-63/32 < 0`, optimal calibrated floor
     in `[50.1337, 50.1339]`, and exact rank-one floor `4825/96`.

4. **`Busemann.pyritohedron_exact_gap`** (**Theorem 5.6(3)**, `thm:tc-gaps`, lines `1614–1618`,
   proved in `Busemann/Pyritohedron.lean`):
   - Proves for the printed sharp-corner pyritohedron form `pyritohedronForm` that the exact
     calibrated floor is `(110 - 2 * Real.sqrt 1261) / 3`, the exact rank-one floor is `528/37`,
     and `(110 - 2 * Real.sqrt 1261) / 3 < 528/37`.

5. **`Busemann.Spherical.choi_parity_block_floor`** (**Theorem 5.1(1) & Appendix B.2**,
   `thm:choi-floor-3d`, lines `1378, 1802–1810`, proved in `Busemann/ChoiBlock.lean`):
   - Evaluates the two `3 × 3` symmetric Choi parity-block Gram matrices directly from `S^2`
     surface integrals (exact rational denominators `3465` and `221 * 3465`) and proves the strict
     factor `13` bound for every nonzero `v : Fin 3 → ℝ`.

6. **`Busemann.strict_frame_calibration`** (**Theorem 2.4(1)**, `thm:one-comp`, lines `640–651`,
   proved in `Busemann/Frames.lean`):
   - For any finite-dimensional isometric slice `ι : E →ₗᵢ[ℝ] X` of a strictly convex real Banach
     space admitting a contractive projection `P : X →L[ℝ] E` (`P ∘ ι = id`, `‖P z‖ ≤ ‖z‖`),
     proves strict determinant calibration `|det (P ∘ L)| < frameDensity μ L` for every injective
     competing frame `L` leaving the slice (including singular projected frames).

7. **`Busemann.hilbert_global_support`** (**Theorem 2.4(1) Hilbert specialization**, proved in
   `Busemann/Hilbert.lean`):
   - Specializes `strict_frame_calibration` via `K.orthogonalProjectionOnto` to every
     finite-dimensional subspace `K` of any real inner product space.

8. **`Busemann.coordinate_Lp_graph_support`** (**Theorem 2.4 coordinate `L_p` slices**, line
   `646`, proved in `Busemann/CoordinatePlanes.lean`):
   - For every real `p > 0` and every nonzero linear map `T : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)`,
     proves that the graph unit ball `{x | powerSum p x + powerSum p (T x) ≤ 1}` has positive
     finite volume strictly smaller than the base power-sum ball `{x | powerSum p x ≤ 1}`.

9. **`Busemann.product_face_tilt_rigidity`** (**Theorem 4.6 face-rigidity core**, `thm:products`,
   lines `1129–1156`, proved in `Busemann/ProductFace.lean`):
   - Proves that convexity of `H : E × Y → ℝ` and flatness on a set `S ⊂ E` force the transverse
     Fréchet derivative at any `a ∈ S` and any interior point `b ∈ interior S` to coincide.

10. **`Busemann.cross_polytope_ridge_floor`** (**Theorem 4.8 Walsh ridge core**,
    `thm:bipyramids-cross`, lines `1174–1194`, proved in `Busemann/Ridge.lean`):
    - Diagonalizes the finite-difference cross-polytope ridge quadratic form `ridgeEnergy` on all
      `2^k` orthants in Walsh coordinates and proves the global lower bound by the mean squared
      contracted tilt across all dimensions `k` (with factor `5/3` from level `4` onward in
      `Busemann/Walsh.lean`).

## 2. Companion Library Modules (`Busemann/`)

All `28` modules under `Busemann/` (`29` library modules including root `Busemann.lean`; `30`
zero-sorry proof modules with `RegistrySolution.lean`) are **100% unconditional** and compile with
zero `sorry` on `[propext, Classical.choice, Quot.sound]`. In addition to the 10 compared targets,
the library proves unconditionally:
- **`Busemann/Gauge.lean` (Theorem 3.1 algebraic/variational core):** `singular_schur_energy` and
  `shear_second_variation` (exact second derivative of `|det(I + t M^T B)| = shearMinorSum M B` in
  arbitrary dimensions).
- **`Busemann/Laguerre.lean`, `ParityModes.lean`, `Orthogonality.lean`, `TensorModes.lean`
  (Theorem 3.3(1) polynomial eigenmode core):** monic generalized Laguerre polynomial bases,
  weighted half-line ODE eigenvalues, positive finite `L^2` norms, multi-index orthogonality, and
  additive tensor eigenvalues in every finite dimension `k`.
- **`Busemann/Tilt.lean`, `TiltTail.lean` (Appendix A.2 analytic tilt minimization & tail core):**
  `tilt_minimum`, `core_variance_margins`, and `subquadratic_tilt_tail` (`(1 + 0.17 R)^2 <
  tiltObjective^3` for `b ≥ 0.2558` and `R ≥ 9/16`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorem 2.1 & Appendix A.1/A.3** (global 3-area convex extension in `L_p` across
  `1.4275 ≤ p ≤ 3.6000` and the 18-file 128-bit FLINT/Arb outward-rounded verification supplement;
  not replayed or imported into Lean);
- **Theorems 2.2–2.3, 2.5–2.6** (uniformly convex rank-1 / finite-`R_far` / open Grassmannian
  collars);
- **Theorems 3.1(1) & 5.7** smooth/polytopal ambient norm realizations on `ℝ^6`, **Theorem 3.2**,
  full self-adjoint `L^2` Laguerre spectral completeness (**Theorem 3.3(2)**), all-dimension
  pure-`C^2` ellipsoid neighborhoods and two-sided `B_p^k` polyconvexity (**Lemmas 3.4–3.5, 3.7,
  Theorems 3.6, 3.8**);
- **Theorems 4.1–4.5, 4.7, 4.9–4.15** (codimension-2 Hamiltonian proof, `O_h` polytopes, prisms,
  cylinders, bipyramids, `ℓ_1`-joins, volume-to-ridge derivation for general cross-polytopes,
  global nonlinear support, and zonoid/even-`H^1` spectral walls);
- Full Sobolev Choi floor `J_*(1) ≥ 0.114` (**Theorem 5.1** beyond the `3 × 3` parity block),
  **Theorems 5.2–5.5**, and **Theorem 5.6(1)–(2)**.

## 4. Verification

Pending independent statement audit and cold verification receipts (`scripts/check.sh`,
`PrintAxioms.lean`, `scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`, and sandboxed
`bwrap` `lake comparator`).
