/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Standalone Palomar Challenge — Busemann's (1949) Convex Extension Conjecture for 3-Area in Lp

Standalone pure-Mathlib statements for the ten main formalized theorems of
*Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area in Lp,
1.4275 <= p <= 3.6* (Dave Goel, v1.01):
1. `Busemann.Spherical.round_integral_three_cones` (Theorem 5.7(1) round-sphere integral Hessian);
2. `Busemann.sphere_choi_certificate` (Theorem 5.7(1) exact 19/13 Choi certificate);
3. `Busemann.rational_three_cone_separation` (Theorem 5.7(1)-(2) sphere & tetrakis 4825/96 separation);
4. `Busemann.pyritohedron_exact_gap` (Theorem 5.6(3) exact pyritohedron gap);
5. `Busemann.Spherical.choi_parity_block_floor` (Theorem 5.1(1) & Appendix B.2 parity-block floor);
6. `Busemann.strict_frame_calibration` (Theorem 2.4(1) Banach determinant calibration);
7. `Busemann.hilbert_global_support` (Theorem 2.4(1) Hilbert specialization);
8. `Busemann.coordinate_Lp_graph_support` (Theorem 2.4 coordinate Lp volume support);
9. `Busemann.product_face_tilt_rigidity` (Theorem 4.6 open-face tilt rigidity);
10. `Busemann.cross_polytope_ridge_floor` (Theorem 4.8 cross-polytope Walsh ridge floor).
-/

@[expose] public section
noncomputable section

namespace Busemann
open Set Finset Real MeasureTheory Metric

abbrev V3 := Fin 3 → ℝ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

def outer (u v : V3) : M3 := fun i j => u i * v j
def diagonalSq (X : M3) := X 0 0 ^ 2 + X 1 1 ^ 2 + X 2 2 ^ 2
def forwardSq (X : M3) := X 0 1 ^ 2 + X 1 2 ^ 2 + X 2 0 ^ 2
def reverseSq (X : M3) := X 1 0 ^ 2 + X 2 1 ^ 2 + X 0 2 ^ 2
def diagonalCross (X : M3) := X 0 0 * X 1 1 + X 1 1 * X 2 2 + X 2 2 * X 0 0
def offCross (X : M3) := X 0 1 * X 1 0 + X 1 2 * X 2 1 + X 2 0 * X 0 2
def frobeniusSq (X : M3) := diagonalSq X + forwardSq X + reverseSq X

def chiral (d c a b : ℝ) (X : M3) :=
  d * diagonalSq X + a * forwardSq X + b * reverseSq X + 2*c*(diagonalCross X + offCross X)

def choiPlus (u v : V3) :=
  diagonalSq (outer u v) + forwardSq (outer u v) - 2*diagonalCross (outer u v)

def cofactor (X : M3) (i j : Fin 3) :=
  X (i+1) (j+1)*X (i+2) (j+2) - X (i+1) (j+2)*X (i+2) (j+1)

def minorCorrection (C X : M3) : ℝ := ∑ i, ∑ j, C i j * cofactor X i j

def calibratedFloors (F : M3 → ℝ) : Set ℝ :=
  {μ | ∃ C : M3, ∀ X : M3, μ*frobeniusSq X ≤ F X + minorCorrection C X}

def rankOneFloors (F : M3 → ℝ) : Set ℝ :=
  {μ | ∀ u v : V3, μ*frobeniusSq (outer u v) ≤ F (outer u v)}

def axis : M3 := !![1,0,0;0,1,0;0,0,1]
def sphereForm := chiral (3188/143) (-38399/3432) (11780/429) (19840/429)
def tetrakisForm := chiral (4329/32) (-549/8) 151 139

def skewSquares (r : ℝ) (X : M3) :=
  (X 0 1-r*X 1 0)^2 + (X 1 2-r*X 2 1)^2 + (X 2 0-r*X 0 2)^2

def pyritohedronForm := chiral 20 (-6) 16 37

def powerSum {k : ℕ} (p : ℝ) (x : Fin k → ℝ) := ∑ i, |x i|^p

variable {k : ℕ}
abbrev Subsets (k : ℕ) := Finset (Fin k)
abbrev Orthants (k : ℕ) := Fin k → Bool

def signFactor (S : Subsets k) (i : Fin k) (b : Bool) : ℝ :=
  if i ∈ S ∧ b = true then -1 else 1

def character (S : Subsets k) (σ : Orthants k) : ℝ := ∏ i, signFactor S i (σ i)
def synthesis (g : Subsets k → ℝ) (σ : Orthants k) := ∑ S, character S σ * g S
def bitSign (b : Bool) : ℝ := if b then -1 else 1
def flip (σ : Orthants k) (j : Fin k) := Function.update σ j (!σ j)
def ridgeDiff (f : Orthants k → ℝ) (j : Fin k) (σ : Orthants k) := (f σ-f (flip σ j))/2
def squareAverage (f : Orthants k → ℝ) := (∑ σ, (f σ)^2)/(2:ℝ)^k

/-- Signed facet coordinates are a_i(σ)=σ_i times the i-th contracted tilt.
Every ridge drops its own coordinate j. -/
def ridgeEnergy (a : Fin k → Orthants k → ℝ) :=
  (∑ j, (squareAverage (fun σ => ∑ i ∈ univ.erase j, ridgeDiff (a i) j σ) +
        ∑ i ∈ univ.erase j, squareAverage (ridgeDiff (a i) j))) -
    (squareAverage (fun σ => ∑ i, a i σ) + ∑ i, squareAverage (a i))

section Frames
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]

def frameBall (L : E →L[ℝ] X) : Set E := {x | ‖L x‖ ≤ 1}

def frameDensity (μ : Measure E) (L : E →L[ℝ] X) :=
  μ.real (closedBall (0:E) 1) / μ.real (frameBall L)
end Frames
end Busemann

namespace Busemann.Spherical
open Real MeasureTheory Set Finset Matrix

def sgn (b : Bool) : ℝ := if b then 1 else -1
def point (s : Fin 3 → Bool) (t θ : ℝ) : V3 :=
  fun i => sgn (s i) * ![sqrt (1-t^2)*sin θ,sqrt (1-t^2)*cos θ,t] i

def sample (f : V3 → ℝ) (t θ : ℝ) : ℝ := (∑ s, f (point s t θ))/8
def longitude (f : V3 → ℝ) (t : ℝ) := (∫ θ in 0..π, sample f t θ)/π
def mean (f : V3 → ℝ) := ∫ t in 0..1, longitude f t
def fourth (x : V3) := x 0^4+x 1^4+x 2^4
def harmonic (x : V3) := 5*fourth x-3
def tilt (x : V3) (i : Fin 3) :=
  20*x i^3-(15*fourth x+3)*x i+5*x i*(x (i+1)^2-x (i+2)^2)

def tiltDifferential (x h : V3) (i : Fin 3) :=
  60*x i^2*h i - 60*(∑ l, x l^3*h l)*x i - (15*fourth x+3)*h i +
  5*h i*(x (i+1)^2-x (i+2)^2) + 10*x i*(x (i+1)*h (i+1)-x (i+2)*h (i+2))

def basisVector (j : Fin 3) : V3 := fun l => if l=j then 1 else 0
def partialTilt (x : V3) (i l : Fin 3) := tiltDifferential x (basisVector l) i
def radialTilt (x : V3) (i : Fin 3) := ∑ l, x l*partialTilt x i l

/-- Pairing of tangent gradients minus the squared scalar contribution at
dimension three, before multiplication by the two graph-coordinate factors. -/
def localGram (x : V3) (i a : Fin 3) :=
  (∑ l, partialTilt x i l * partialTilt x a l) - radialTilt x i * radialTilt x a -
    4*tilt x i*tilt x a

def scaledHessianDensity (X : M3) (x : V3) :=
  let U (l : Fin 3) := ∑ i, (∑ j, X i j*x j)*partialTilt x i l
  let g := ∑ i, (∑ j, X i j*x j)*tilt x i
  (∑ l, U l^2) - (∑ l, x l*U l)^2 - 4*g^2

def roundHessian (X : M3) := mean (scaledHessianDensity X) / mean (fun x => harmonic x^2)

theorem round_integral_three_cones :
    (∀ i j : Fin 3, mean (fun x => tilt x i*x j) = 0) ∧
    (∀ X : M3, roundHessian X = sphereForm X) ∧
    roundHessian axis / frobeniusSq axis = -1/12 ∧
    (∃ μ ∈ Icc (15.6211:ℝ) 15.6213, IsGreatest (calibratedFloors roundHessian) μ) ∧
    (65/4:ℝ) ∈ rankOneFloors roundHessian := by
  sorry

theorem choi_parity_block_floor :
    let φ (x : V3) : V3 := ![2*x 2*x 0^2*x 1^2, -x 2*(1-x 2^2)*(1-2*x 2^2), -(x 2)^3*(1-2*x 2^2)]
    let w (x : V3) := 1-4*(x 0^2*x 1^2+x 1^2*x 2^2+x 2^2*x 0^2)+16*x 0^2*x 1^2*x 2^2
    let E : M3 := fun i j => mean (fun x => φ x i*φ x j)
    let D : M3 := fun i j => mean (fun x => w x*φ x i*φ x j)
    let C : M3 := (1/15:ℝ) • !![1,-1,0;-1,7/2,1;0,1,3]
    (3465:ℝ) • E = !![12,-20,-2;-20,72,38;-2,38,215] ∧
      (221*3465:ℝ) • D = !![620,-1140,-50;-1140,5672,3542;-50,3542,32175] ∧
      ∃ G : M3, C*G=1 ∧ G*C=1 ∧ ∀ v : V3, v≠0 →
        v ⬝ᵥ (D *ᵥ v) < 13*((E *ᵥ v) ⬝ᵥ (G *ᵥ (E *ᵥ v))) := by
  sorry
end Busemann.Spherical

namespace Busemann
open Set Real MeasureTheory Metric

theorem rational_three_cone_separation :
    sphereForm axis / frobeniusSq axis = -1/12 ∧
    (∃ μ ∈ Icc (15.6211:ℝ) 15.6213, IsGreatest (calibratedFloors sphereForm) μ) ∧
    (65/4:ℝ) ∈ rankOneFloors sphereForm ∧
    tetrakisForm axis / frobeniusSq axis = -63/32 ∧
    (∃ μ ∈ Icc (50.1337:ℝ) 50.1339, IsGreatest (calibratedFloors tetrakisForm) μ) ∧
    IsGreatest (rankOneFloors tetrakisForm) (4825/96) := by
  sorry

theorem sphere_choi_certificate (u v : V3) :
    let X := outer u v
    sphereForm X - 65/4 * frobeniusSq X =
      (3457/572) * choiPlus v u + (49/3)/(19/13) * skewSquares (19/13) X +
      (11780/429-65/4-(49/3)/(19/13)) * forwardSq X +
      (19840/429-3188/143-(49/3)*(19/13)) * reverseSq X := by
  sorry

theorem pyritohedron_exact_gap :
    IsGreatest (calibratedFloors pyritohedronForm) ((110-2*Real.sqrt 1261)/3) ∧
    IsGreatest (rankOneFloors pyritohedronForm) (528/37) ∧
    (110-2*Real.sqrt 1261)/3 < 528/37 := by
  sorry

theorem strict_frame_calibration {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (ι : E →ₗᵢ[ℝ] X) (P : X →L[ℝ] E) (fix : ∀ x, P (ι x) = x) (contract : ∀ z, ‖P z‖ ≤ ‖z‖)
    (L : E →L[ℝ] X) (inj : Function.Injective L) (different : ∃ x, L x ≠ ι (P (L x))) :
    |LinearMap.det (P.comp L).toLinearMap| < frameDensity μ L := by
  sorry

theorem hilbert_global_support {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : Submodule ℝ X) [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (L : K →L[ℝ] X)
    (inj : Function.Injective L) (different : ∃ x, L x ∉ K) :
    |LinearMap.det (K.orthogonalProjectionOnto.comp L).toLinearMap| < frameDensity μ L := by
  sorry

theorem coordinate_Lp_graph_support {k m : ℕ} {p : ℝ} (hp : 0 < p)
    (T : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (nonzero : T≠0) :
    let K := {x : Fin k → ℝ | powerSum p x ≤ 1}
    let graph := {x : Fin k → ℝ | powerSum p x + powerSum p (T x) ≤ 1}
    0 < Measure.real volume graph ∧ 1 < Measure.real volume K / Measure.real volume graph := by
  sorry

theorem product_face_tilt_rigidity {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : E × Y → ℝ} (hH : ConvexOn ℝ univ H)
    {S : Set E} {c : ℝ} (flat : ∀ x ∈ S, H (x,0) = c)
    {a b : E} (ha : a ∈ S) (hb : b ∈ interior S)
    {A B : Y →L[ℝ] ℝ} (hA : HasFDerivAt (fun y => H (a,y)) A 0)
    (hB : HasFDerivAt (fun y => H (b,y)) B 0) : A = B := by
  sorry

theorem cross_polytope_ridge_floor {k : ℕ} (g : Subsets k → Fin k → ℝ)
    (gauge : ∀ S, (¬ Odd S.card ∨ S.card < 3) → ∀ i, g S i = 0) :
    (∑ σ : Orthants k, ∑ i, (synthesis (fun S => g S i) σ)^2) / (2:ℝ)^k ≤
      ridgeEnergy (fun i σ => bitSign (σ i)*synthesis (fun S => g S i) σ) := by
  sorry
end Busemann
