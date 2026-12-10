/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Walsh
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace Busemann
open Set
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

section Ridge
open Finset
variable {k : ℕ}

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
end Ridge

end Busemann

namespace Busemann.Spherical
open Real MeasureTheory Set Finset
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

end Busemann.Spherical
