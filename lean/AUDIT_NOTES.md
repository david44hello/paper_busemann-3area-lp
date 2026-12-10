# Audit Notes (Paper v1.01)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.01`
LaTeX source of *Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area
in $L_p$, $1.4275 \le p \le 3.6$* (Dave Goel, December 9, 2026, 37 pp.; Zenodo
`10.5281/zenodo.25012862`, Concept DOI `10.5281/zenodo.25012861`, Hexagon `2612.00934`):

| File | MD5 |
| --- | --- |
| `busemann_059A_v1.01.tex` | `45827bb2173c91af4c282b08b0105775` |
| `busemann_059A_v1.01.pdf` | `365214279a5a5ffda88b4ef1b1aaca97` |

## External Inputs & Scope Caveats

1. **100% Unconditional Formalization (ZERO external hypotheses, ZERO custom postulates, ZERO Arb imports):**
   All ten standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` and all `28`
   companion library modules under `lean/Busemann/` (`29` library modules including root
   `lean/Busemann.lean`, `30` zero-sorry proof modules with `lean/RegistrySolution.lean`) are
   **100% unconditional**, depending strictly on Mathlib and Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`). None of the paper's 128-bit FLINT/Arb C
   verifiers are imported or replayed in Lean.
2. **Concrete Representation in `RegistryChallenge.lean` (231 lines):**
   - `roundHessian` evaluates the surface average on `S^2` via explicit cylindrical `(t, θ)`
     iterated interval integrals over `t ∈ [0, 1]`, `θ ∈ [0, π]` averaged across the 8 octant
     signs, recovering the exact rational quadratic form `sphereForm` from the printed polynomial
     tilt `tilt x i`.
   - `calibratedFloors F` and `rankOneFloors F` define the exact polyconvex (9-parameter minor
     correction `minorCorrection C X`) and rank-one convexity floor sets on `M_{3 × 3}(ℝ)`.
   - `strict_frame_calibration` and `hilbert_global_support` use Mathlib's additive Haar measure
     `μ` (`IsAddHaarMeasure`) on finite-dimensional real Banach/Hilbert slices with `frameDensity μ L := μ.real (closedBall 0 1) / μ.real {x | ‖L x‖ ≤ 1}`.
   - `cross_polytope_ridge_floor` acts directly on the finite-difference ridge quadratic form
     `ridgeEnergy` over all `2^k` orthants `Fin k → Bool` via Walsh synthesis.
3. **Honest Partial Scope Boundary:**
   - **NOT formalized in Lean:** Theorem 2.1 (global 3-area convex extension in `L_p` for
     `1.4275 <= p <= 3.6000` and its 18-file 128-bit FLINT/Arb outward-rounded verification
     supplement), Theorems 2.2–2.3, 2.5–2.6, smooth/polytopal ambient norm realizations on `ℝ^6`
     (Theorems 3.1(1) & 5.7), Theorem 3.2, full self-adjoint `L^2` Laguerre spectral completeness
     (Theorem 3.3(2)), all-dimension pure-`C^2` ellipsoid neighborhoods and two-sided `B_p^k`
     polyconvexity (Lemmas 3.4–3.5, 3.7, Theorems 3.6, 3.8), Theorems 4.1–4.5, 4.7, 4.9–4.15, the
     full Sobolev Choi floor `J_*(1) >= 0.114` (Theorem 5.1 beyond the 3×3 parity block),
     Theorems 5.2–5.5, and Theorem 5.6(1)–(2).
   - All excluded results are recorded honestly in `CLAIM_MAP.tsv` and `formalization.yaml`.
4. **Kernel & Comparator hygiene:**
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `Busemann/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `10` deliberate statement-side `sorry`
     placeholders (`231` lines, lines `153, 165, 178, 186, 192, 201, 208, 215, 224, 230`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
