/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.BlockTables
import Mathlib.Tactic

/-! # Constructive strict factor 13 for the symmetric parity block -/

@[expose] public section
noncomputable section
namespace Busemann.Spherical.Block
open Matrix

def ordinaryGram : M3 := fun i j => mean (fun x => basisFn x i*basisFn x j)
def weightedGram : M3 := fun i j => mean (fun x => detWeight x*basisFn x i*basisFn x j)
def normalGram : M3 := (1/15:ℝ) • !![1,-1,0;-1,7/2,1;0,1,3]
def inverseNormal : M3 := (15/13:ℝ) • !![19,6,-2;6,6,-2;-2,-2,5]
def sylvester : M3 := !![345632,-881440,-122376;-881440,3273308,5260624;-122376,5260624,38534028]

private theorem blocks (i j : Fin 3) :
    ordinaryGram i j = P i j / 3465 ∧ weightedGram i j = D i j / (221*3465) :=
  ⟨by simpa [ordinaryGram] using ordinary_moments i j,weighted_moments i j⟩

private theorem matrix_identity :
    (221*3465^2/15:ℝ) • ((13:ℝ) • (ordinaryGramᵀ*inverseNormal*ordinaryGram) - weightedGram) = sylvester := by
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,
    fun i j => (blocks i j).1,fun i j => (blocks i j).2,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num [inverseNormal,P,D,sylvester,Matrix.smul_apply]

private theorem sylvester_lower (x : V3) : x ⬝ᵥ x ≤ x ⬝ᵥ (sylvester *ᵥ x) := by
  let a : ℝ := 345631
  let b : ℝ := 3273307
  let c : ℝ := 38534027
  let d : ℝ := -881440
  let e : ℝ := -122376
  let f : ℝ := 5260624
  have h₂ : 0 < a*b-d^2 := by norm_num [a,b,d]
  have h₃ : 0 < a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2 := by norm_num [a,b,c,d,e,f]
  have pos : 0 ≤ a*x 0^2+b*x 1^2+c*x 2^2+2*(d*x 0*x 1+e*x 0*x 2+f*x 1*x 2) := by
    apply nonneg_of_mul_nonneg_right (a := a*(a*b-d^2)) _ (mul_pos (by norm_num [a]) h₂)
    nlinarith only [mul_nonneg h₂.le (sq_nonneg (a*x 0+d*x 1+e*x 2)),
      sq_nonneg ((a*b-d^2)*x 1+(a*f-d*e)*x 2),mul_nonneg (mul_nonneg (by norm_num [a] : 0≤a) h₃.le) (sq_nonneg (x 2))]
  norm_num [Matrix.mulVec,dotProduct,sylvester,Fin.sum_univ_three]
  dsimp [a,b,c,d,e,f] at pos
  linarith only [pos]

/-- Exact normalized sphere Gram matrices give the strict variational upper
bound 13. The middle inverse is also certified on both sides. -/
theorem constructive_block_bound :
    normalGram * inverseNormal = 1 ∧ inverseNormal * normalGram = 1 ∧
      ∀ v : V3, v ≠ 0 →
        v ⬝ᵥ (weightedGram *ᵥ v) < 13*((ordinaryGram *ᵥ v) ⬝ᵥ (inverseNormal *ᵥ (ordinaryGram *ᵥ v))) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [normalGram,inverseNormal,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_three,Matrix.one_apply]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [normalGram,inverseNormal,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_three,Matrix.one_apply]
  intro v hv
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  have vp : 0 < v ⬝ᵥ v := (sq_pos_of_ne_zero hi).trans_le (by
    simpa [dotProduct,pow_two] using Finset.single_le_sum (f := fun j => v j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have positive := vp.trans_le (sylvester_lower v)
  rw [←matrix_identity] at positive
  simp only [Matrix.smul_mulVec,Matrix.sub_mulVec,dotProduct_smul,dotProduct_sub,Matrix.mulVec_mulVec,
    smul_eq_mul] at positive
  have assoc : v ⬝ᵥ ((ordinaryGramᵀ*inverseNormal*ordinaryGram) *ᵥ v) =
      (ordinaryGram *ᵥ v) ⬝ᵥ (inverseNormal *ᵥ (ordinaryGram *ᵥ v)) := by
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
  rw [assoc] at positive
  linarith

end Busemann.Spherical.Block
