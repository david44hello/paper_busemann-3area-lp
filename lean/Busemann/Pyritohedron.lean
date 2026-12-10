/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Calibration
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-! # Exact rank-one and calibrated floors of the rational pyritohedron form -/

@[expose] public section
noncomputable section
namespace Busemann
open Set

private theorem three_le_sum {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (mul : a*b*c=1) : 3 ≤ a+b+c := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := (1:ℝ)/3) (w₂ := (1:ℝ)/3) (w₃ := (1:ℝ)/3)
    (by norm_num) (by norm_num) (by norm_num) ha.le hb.le hc.le (by norm_num)
  rw [← Real.mul_rpow ha.le hb.le,← Real.mul_rpow (mul_pos ha hb).le hc.le,mul,Real.one_rpow] at h
  linarith

private theorem spread {p q r s t w m : ℝ} (hm : 0 < m) (h₁ : m ≤ p*s)
    (h₂ : m ≤ q*t) (h₃ : m ≤ r*w) (balance : p*q*r=s*t*w) :
    848*m ≤ (8*p-29*s)^2+(8*q-29*t)^2+(8*r-29*w)^2 := by
  have hps := hm.trans_le h₁
  have hqt := hm.trans_le h₂
  have hrw := hm.trans_le h₃
  have hp := left_ne_zero_of_mul hps.ne'
  have hs := right_ne_zero_of_mul hps.ne'
  have hq := left_ne_zero_of_mul hqt.ne'
  have ht := right_ne_zero_of_mul hqt.ne'
  have hr := left_ne_zero_of_mul hrw.ne'
  have hw := right_ne_zero_of_mul hrw.ne'
  have pos {x y : ℝ} (h : 0 < x*y) : 0 < x/y := div_pos_iff.mpr (mul_pos_iff.mp h)
  have am := three_le_sum (pos hps) (pos hqt) (pos hrw) (by field_simp; linarith only [balance])
  have gm := three_le_sum (pos (mul_comm p s ▸ hps)) (pos (mul_comm q t ▸ hqt))
    (pos (mul_comm r w ▸ hrw)) (by field_simp; linarith only [balance])
  let G (x y : ℝ) := 64*(x/y)+841*(y/x)-464
  have scale (x y : ℝ) (h : 0 < x*y) (le : m ≤ x*y) : m*G x y ≤ (8*x-29*y)^2 := by
    have e : x*y*G x y = (8*x-29*y)^2 := by
      dsimp [G]; field_simp [left_ne_zero_of_mul h.ne',right_ne_zero_of_mul h.ne']; ring
    have g : 0 ≤ G x y := nonneg_of_mul_nonneg_right (e ▸ sq_nonneg _) h
    exact (mul_le_mul_of_nonneg_right le g).trans_eq e
  have big : 848 ≤ G p s + G q t + G r w := by dsimp [G]; linarith only [am,gm]
  nlinarith only [mul_le_mul_of_nonneg_left big hm.le,scale p s hps h₁,scale q t hqt h₂,scale r w hrw h₃]

private theorem lower_pyrito (u v : V3) : (528/37)*frobeniusSq (outer u v) ≤ pyritohedronForm (outer u v) := by
  let X := outer u v
  let x := X 0 0
  let y := X 1 1
  let z := X 2 2
  let m := min (x*y) (min (y*z) (z*x))
  let sqs := (8*X 0 1-29*X 1 0)^2 + (8*X 1 2-29*X 2 1)^2 + (8*X 2 0-29*X 0 2)^2
  have quad : 0 ≤ diagonalSq X - 2*diagonalCross X + 4*m := by
    change 0 ≤ x^2+y^2+z^2-2*(x*y+y*z+z*x)+4*min (x*y) (min (y*z) (z*x))
    rcases le_total (x*y) (min (y*z) (z*x)) with h|h
    · rw [min_eq_left h]; nlinarith only [sq_nonneg (x+y-z)]
    · rw [min_eq_right h]; rcases le_total (y*z) (z*x) with e|e
      · rw [min_eq_left e]; nlinarith only [sq_nonneg (y+z-x)]
      · rw [min_eq_right e]; nlinarith only [sq_nonneg (z+x-y)]
  have big : 848*m ≤ sqs := by
    by_cases hm : 0 < m
    · apply spread hm
      · convert min_le_left (x*y) (min (y*z) (z*x)) using 1 <;> dsimp [X,x,y,m,outer] <;> ring
      · convert (min_le_right (x*y) (min (y*z) (z*x))).trans (min_le_left ..) using 1 <;>
          dsimp [X,y,z,m,x,outer] <;> ring
      · convert (min_le_right (x*y) (min (y*z) (z*x))).trans (min_le_right ..) using 1 <;>
          dsimp [X,x,y,z,m,outer] <;> ring
      · dsimp [X,outer]; ring
    · have h : 0 ≤ sqs := by dsimp [sqs]; positivity
      linarith
  have e : 37*pyritohedronForm X - 528*frobeniusSq X = 212*(diagonalSq X-2*diagonalCross X)+sqs := by
    simp [X,pyritohedronForm,chiral,frobeniusSq,diagonalSq,diagonalCross,offCross,forwardSq,reverseSq,sqs,outer]
    <;> ring
  change (528/37)*frobeniusSq X ≤ pyritohedronForm X
  linarith only [quad,big,e]

theorem pyritohedron_exact_gap :
    IsGreatest (calibratedFloors pyritohedronForm) ((110-2*Real.sqrt 1261)/3) ∧
    IsGreatest (rankOneFloors pyritohedronForm) (528/37) ∧
    (110-2*Real.sqrt 1261)/3 < 528/37 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1261)
  have h35 : 35 < Real.sqrt 1261 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h36 : Real.sqrt 1261 < 36 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_,⟨lower_pyrito,?_⟩,by linarith⟩
  · apply exact_chiral_floor <;> nlinarith
  · intro μ h
    let t := Real.sqrt 232
    have ht : t^2=232 := Real.sq_sqrt (by norm_num)
    have ub := h ![t,8,0] ![8,t,0]
    norm_num [pyritohedronForm,chiral,frobeniusSq,diagonalSq,diagonalCross,offCross,
      forwardSq,reverseSq,outer] at ub
    ring_nf at ub
    simp only [ht,show t^4=232^2 by rw [← ht]; ring] at ub
    linarith

end Busemann
