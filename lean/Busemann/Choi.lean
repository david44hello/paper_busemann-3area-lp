/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.ChoiData
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The cyclic Choi biquadratic forms on real three-space -/

@[expose] public section
namespace Busemann
theorem offCross_outer (u v : V3) : offCross (outer u v) = diagonalCross (outer u v) := by
  unfold outer offCross diagonalCross
  ring

private theorem cyclic_min {a b c : ℝ} (hc : 0 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    0 ≤ a^2*b + b^2*c + c^2*a - 3*a*b*c := by
  nlinarith only [mul_nonneg hc (sq_nonneg (a-b)),
    mul_nonneg hc (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)),
    mul_nonneg (sq_nonneg (a-c)) (sub_nonneg.mpr hb)]

private theorem cyclic_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a^2*b + b^2*c + c^2*a - 3*a*b*c := by
  rcases le_total a b with hab|hba
  · rcases le_total a c with hac|hca
    · linarith only [cyclic_min ha hab hac]
    · exact cyclic_min hc hca (hca.trans hab)
  · rcases le_total b c with hbc|hcb
    · linarith only [cyclic_min hb hbc hba]
    · exact cyclic_min hc (hcb.trans hba) hcb

/-- Fraction-free completion of squares for a symmetric three-by-three block. -/
private theorem psd_of_minors {a b c d e f : ℝ} (ha : 0 < a) (hab : 0 < a*b-d^2)
    (hdet : 0 ≤ a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2) (x y z : ℝ) :
    0 ≤ a*x^2 + b*y^2 + c*z^2 + 2*(d*x*y+e*x*z+f*y*z) := by
  apply nonneg_of_mul_nonneg_right (a := a*(a*b-d^2)) _ (mul_pos ha hab)
  nlinarith only [mul_nonneg hab.le (sq_nonneg (a*x+d*y+e*z)),
    sq_nonneg ((a*b-d^2)*y+(a*f-d*e)*z),mul_nonneg (mul_nonneg ha.le hdet) (sq_nonneg z)]

theorem choiPlus_nonneg (u v : V3) : 0 ≤ choiPlus u v := by
  let x := u 0
  let y := u 1
  let z := u 2
  change 0 ≤ (x*v 0)^2 + (y*v 1)^2 + (z*v 2)^2 +
    ((x*v 1)^2 + (y*v 2)^2 + (z*v 0)^2) -
    2*(x*v 0*(y*v 1)+y*v 1*(z*v 2)+z*v 2*(x*v 0))
  by_cases hx : x = 0
  · rw [hx]
    nlinarith only [sq_nonneg (y*v 1-z*v 2),sq_nonneg (y*v 2),sq_nonneg (z*v 0)]
  have hp := sq_pos_of_ne_zero hx
  have minor : 0 < (x^2+z^2)*(y^2+x^2)-(-x*y)^2 := by
    nlinarith only [mul_pos hp hp,sq_nonneg (z*y),sq_nonneg (z*x)]
  have det : 0 ≤ (x^2+z^2)*(y^2+x^2)*(z^2+y^2)+2*(-x*y)*(-x*z)*(-y*z)-
      (x^2+z^2)*(-y*z)^2-(y^2+x^2)*(-x*z)^2-(z^2+y^2)*(-x*y)^2 := by
    linarith only [cyclic_nonneg (sq_nonneg x) (sq_nonneg y) (sq_nonneg z)]
  linarith only [psd_of_minors (add_pos_of_pos_of_nonneg hp (sq_nonneg z)) minor det (v 0) (v 1) (v 2)]

end Busemann
