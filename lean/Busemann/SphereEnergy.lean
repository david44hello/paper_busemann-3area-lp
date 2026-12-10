/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.SphereTables
public import Busemann.ThreeCone
import Mathlib.Tactic

/-! # Three-cone separation of the actual normalized round-slice integral -/

@[expose] public section
noncomputable section
namespace Busemann.Spherical
open Set
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def invariantEntry (i j a b : Fin 3) : ℚ :=
  if i=j ∧ a=b then (if i=a then 3188/143 else -38399/3432)
  else if i=a ∧ j=b then (if j=i+1 then 11780/429 else 19840/429)
  else if i=b ∧ j=a then -38399/3432 else 0

private theorem moment_table : ∀ i j a b : Fin 3,
    momentSum (incidence j 0+incidence b 0) (incidence j 1+incidence b 1)
      (incidence j 2+incidence b 2) (gramTerms i a) = 16/21*invariantEntry i j a b := by
  decide +kernel

private theorem harmonic_norm : mean (fun x => harmonic x^2) = 16/21 := by
  simp_rw [harmonic_terms_eq,mean_series]
  rw [show momentSum 0 0 0 harmonicTerms = (16/21:ℚ) by decide +kernel]
  norm_num

theorem gauge_moments (i j : Fin 3) : mean (fun x => tilt x i*x j) = 0 := by
  have shift (L : List Term) (x : V3) : series 0 0 0 L x*x j =
      series (incidence j 0) (incidence j 1) (incidence j 2) L x := by
    induction L with
    | nil => simp [series]
    | cons q L ih =>
      simp only [series,add_mul,ih,Nat.zero_add]
      congr 1
      fin_cases j <;> norm_num [incidence,mono,pow_add] <;> ring
  have tab : ∀ i j : Fin 3,
      momentSum (incidence j 0) (incidence j 1) (incidence j 2) (tiltTerms i)=0 := by decide +kernel
  simp_rw [tilt_terms_eq,shift,mean_series,tab,Rat.cast_zero]

theorem round_hessian_eq (X : M3) : roundHessian X = sphereForm X := by
  have entry (i j a b : Fin 3) : mean (fun x => x j*x b*localGram x i a) =
      (16/21:ℝ)*(invariantEntry i j a b : ℝ) := by
    simp_rw [gram_terms_eq,weighted_series,mean_series,moment_table]
    norm_num
  simp only [roundHessian,harmonic_norm,gram_integral,entry]
  norm_num [Fin.sum_univ_three,invariantEntry,sphereForm,chiral,frobeniusSq,
    diagonalSq,forwardSq,reverseSq,diagonalCross,offCross]
  <;> ring

/-- The polynomial tilt is gauge-fixed. Its round second-variation energy is
raw negative in the identity direction, admits a positive optimal minor
calibration, and satisfies the stronger rank-one floor certified by k²=19/13. -/
theorem round_integral_three_cones :
    (∀ i j : Fin 3, mean (fun x => tilt x i*x j) = 0) ∧
    (∀ X : M3, roundHessian X = sphereForm X) ∧
    roundHessian axis / frobeniusSq axis = -1/12 ∧
    (∃ μ ∈ Icc (15.6211:ℝ) 15.6213, IsGreatest (calibratedFloors roundHessian) μ) ∧
    (65/4:ℝ) ∈ rankOneFloors roundHessian := by
  have eq := funext round_hessian_eq
  exact ⟨gauge_moments,round_hessian_eq,eq ▸ rational_three_cone_separation.1,
    eq ▸ rational_three_cone_separation.2.1,eq ▸ sphere_rankOne⟩

end Busemann.Spherical
