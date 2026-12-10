/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Tilt
import Mathlib.Tactic

/-! # The continuous subquadratic large-tilt tail in Appendix A -/

@[expose] public section
namespace Busemann
open Set

/-- For every admissible anisotropy z, the squared optimized bound exceeds
the squared supporting line on the whole unbounded interval R ≥ 9/16. -/
theorem subquadratic_tilt_tail {b R : ℝ} (hb : (0.2558:ℝ) ≤ b) (hR : 9/16 ≤ R)
    {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    (1+0.1700*R)^2 < (tiltObjective b R z)^3 := by
  obtain ⟨u,hu,hcrit,hmin⟩ := tilt_minimum (R := R) (by norm_num : 0 ≤ (0.2558:ℝ))
  have hpos : 0 < R := by linarith
  have den : 0 < 3*(2+u) := by linarith [hu.1]
  have large : (1+0.1700*R)^2 < 1+tiltFactor u*0.2558*R^2 := by
    by_cases short : R ≤ 1.15
    · have ub : (0.59:ℝ) ≤ u := by
        by_contra! small
        have e : (1+9*(0.2558:ℝ)*R^2)*u^2 ≤ (1+9*0.2558*1.15^2)*0.59^2 := by
          gcongr <;> first | exact hpos.le | exact hu.1.le | exact small.le
        linarith
      have K : (2.5:ℝ) ≤ tiltFactor u := by
        apply (le_div_iff₀ den).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr ub) (by linarith [hu.2] : 0 ≤ 12.5-u-0.59)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr K) (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.2558) (sq_nonneg R)),
        mul_pos hpos (by linarith : 0 < (2.5*0.2558-0.17^2)*R-0.34)]
    · have K : (4/3:ℝ) ≤ tiltFactor u := by
        apply (le_div_iff₀ den).mpr
        nlinarith only [mul_nonneg hu.1.le (by linarith [hu.2] : 0 ≤ 16-u)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr K) (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.2558) (sq_nonneg R)),
        mul_pos hpos (by linarith : 0 < ((4/3)*0.2558-0.17^2)*R-0.34)]
  apply (large.trans_le (hmin.2 (mem_image_of_mem _ hz))).trans_le
  apply pow_le_pow_left₀
  · unfold tiltObjective; positivity
  · unfold tiltObjective
    gcongr

end Busemann
