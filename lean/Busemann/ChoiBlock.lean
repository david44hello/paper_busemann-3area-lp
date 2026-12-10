/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.BlockFloor
import Mathlib.Tactic

/-! # The symmetric three-dimensional Choi parity block on the sphere -/

@[expose] public section
noncomputable section
namespace Busemann.Spherical
open Matrix

/-- The denominators 3465 and 221·3465 are obtained from genuine normalized
surface integrals. On these three modes the determinant-weighted Gram form
is strictly below the calibrated factor 13 for every nonzero test vector. -/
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
  change (3465:ℝ) • Block.ordinaryGram = Block.P ∧
    (221*3465:ℝ) • Block.weightedGram = Block.D ∧ _
  refine ⟨?_,?_,Block.inverseNormal,Block.constructive_block_bound⟩
  · ext i j
    change 3465*mean (fun x => Block.basisFn x i*Block.basisFn x j)=_
    have eq := Block.ordinary_moments i j
    simp only [one_mul] at eq
    rw [eq]; ring
  · ext i j
    change (221*3465)*mean (fun x => Block.detWeight x*Block.basisFn x i*Block.basisFn x j)=_
    rw [Block.weighted_moments]; ring

end Busemann.Spherical
