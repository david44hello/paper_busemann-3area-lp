/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Choi
import Mathlib.Tactic

/-! # Primal and dual minor calibrations for chiral forms -/

@[expose] public section
namespace Busemann
open Set

theorem calibratedFloors_subset_rankOneFloors (F : M3 → ℝ) :
    calibratedFloors F ⊆ rankOneFloors F := by
  intro μ ⟨C,hC⟩ u v
  have h (i j) : cofactor (outer u v) i j = 0 := by unfold cofactor outer; ring
  simpa [minorCorrection,h] using hC (outer u v)

private theorem diagonal_correction (h : ℝ) (X : M3) :
    minorCorrection (fun i j => if i = j then h else 0) X =
      h * (diagonalCross X - offCross X) := by
  simp [minorCorrection,cofactor,Fin.sum_univ_three,diagonalCross,offCross,Fin.reduceFinMk]
  <;> ring

private theorem two_sq {A B C : ℝ} (hA : 0 < A) (hd : C^2 ≤ 4*A*B) (x y : ℝ) :
    0 ≤ A*x^2+B*y^2+C*x*y := by
  apply nonneg_of_mul_nonneg_right (a := 4*A) _ (by positivity)
  nlinarith only [sq_nonneg (2*A*x+C*y),mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)]

theorem chiral_calibration {d c a b μ : ℝ} (hd : μ ≤ d) (ha : μ < a)
    (hs : (d+4*c-μ)^2 ≤ 4*(a-μ)*(b-μ)) : μ ∈ calibratedFloors (chiral d c a b) := by
  refine ⟨fun i j => if i=j then μ-d-2*c else 0,fun X => ?_⟩
  rw [diagonal_correction]
  have diag : 0 ≤ diagonalSq X - diagonalCross X := by
    unfold diagonalSq diagonalCross
    nlinarith only [sq_nonneg (X 0 0-X 1 1),sq_nonneg (X 1 1-X 2 2),sq_nonneg (X 2 2-X 0 0)]
  unfold frobeniusSq chiral
  have hd' := mul_nonneg (sub_nonneg.mpr hd) diag
  unfold forwardSq reverseSq offCross
  linarith only [hd',two_sq (sub_pos.mpr ha) hs (X 0 1) (X 1 0),
    two_sq (sub_pos.mpr ha) hs (X 1 2) (X 2 1),two_sq (sub_pos.mpr ha) hs (X 2 0) (X 0 2)]

private def edge₀ (r : ℝ) : M3 := !![0,r,0;1,0,0;0,0,0]
private def edge₁ (r : ℝ) : M3 := !![0,0,0;0,0,r;0,1,0]
private def edge₂ (r : ℝ) : M3 := !![0,0,1;0,0,0;r,0,0]

/-- The four matrices cancel every minor, even for nonsymmetric corrections. -/
theorem chiral_dual {d c a b μ : ℝ} (hμ : μ ∈ calibratedFloors (chiral d c a b))
    (r : ℝ) (hr : 0 ≤ r) : μ * (r^2+r+1) ≤ a*r^2 + (d+4*c)*r + b := by
  obtain ⟨C,h⟩ := hμ
  have hi := mul_le_mul_of_nonneg_left (h axis) hr
  have hp := add_le_add (add_le_add hi (h (edge₀ r))) (add_le_add (h (edge₁ r)) (h (edge₂ r)))
  norm_num [frobeniusSq,chiral,minorCorrection,cofactor,Fin.sum_univ_three,
    axis,edge₀,edge₁,edge₂,forwardSq,reverseSq,diagonalSq,diagonalCross,offCross] at hp
  linarith only [hp]

/-- At the determinant root the explicit primal shift and four-point dual witness
attain exactly the same floor, proving optimality over all nine minor coefficients. -/
theorem exact_chiral_floor {d c a b μ : ℝ} (hd : μ ≤ d) (ha : μ < a) (hc : d+4*c ≤ μ)
    (he : (d+4*c-μ)^2 = 4*(a-μ)*(b-μ)) :
    IsGreatest (calibratedFloors (chiral d c a b)) μ := by
  refine ⟨chiral_calibration hd ha he.le,?_⟩
  intro t ht
  let r := (μ-d-4*c)/(2*(a-μ))
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have eq : a*r^2+(d+4*c)*r+b = μ*(r^2+r+1) := by
    dsimp [r]
    field_simp [ne_of_gt (sub_pos.mpr ha)]
    linear_combination (a-μ)*(-he)
  have h := chiral_dual ht r hr
  rw [eq] at h
  exact le_of_mul_le_mul_right h (by positivity)

end Busemann
