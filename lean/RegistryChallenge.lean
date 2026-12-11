/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A strict gap for a specific quadratic form on real 3 × 3 matrices

The comparison takes the coefficients (20, −6, 16, 37) in Theorem 5.6(3) as
given. It compares the two optimal bounds for this form alone. The geometric
origin of the coefficients, any general symmetry classification and the global
convex extension problem are outside the statement.
-/

@[expose] public section
noncomputable section

namespace Busemann
open Set Finset Real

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

def cofactor (X : M3) (i j : Fin 3) :=
  X (i+1) (j+1)*X (i+2) (j+2) - X (i+1) (j+2)*X (i+2) (j+1)

def minorCorrection (C X : M3) : ℝ := ∑ i, ∑ j, C i j * cofactor X i j

def calibratedFloors (F : M3 → ℝ) : Set ℝ :=
  {μ | ∃ C : M3, ∀ X : M3, μ*frobeniusSq X ≤ F X + minorCorrection C X}

def rankOneFloors (F : M3 → ℝ) : Set ℝ :=
  {μ | ∀ u v : V3, μ*frobeniusSq (outer u v) ≤ F (outer u v)}

def pyritohedronForm := chiral 20 (-6) 16 37

/-- The largest μ for which some fixed linear combination of the nine signed
minors of order two makes the corrected form at least μ times the squared
Frobenius norm for every real 3 × 3 matrix is (110 − 2√1261)/3. On all real
outer products the optimal coefficient is 528/37, strictly larger. -/
theorem pyritohedron_exact_gap :
    IsGreatest (calibratedFloors pyritohedronForm) ((110-2*Real.sqrt 1261)/3) ∧
    IsGreatest (rankOneFloors pyritohedronForm) (528/37) ∧
    (110-2*Real.sqrt 1261)/3 < 528/37 := by
  sorry

end Busemann
