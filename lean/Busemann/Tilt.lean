/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Exact minimization in the Lewis large-tilt reduction -/

@[expose] public section
noncomputable section
namespace Busemann
open Set

def tiltObjective (b R z : ℝ) := ((z+2/Real.sqrt z)/3)^2 + b*z^2*R^2

def tiltFactor (u : ℝ) := (8+20*u-u^2)/(3*(2+u))

/-- With z=s² the objective is (A s⁴ + 4s + 4/s²)/9. At its critical
point t its tangent in s vanishes; both tangent remainders are nonnegative. -/
private theorem tilt_min {A t s : ℝ} (ha : 0 < A) (ht : 0 < t) (hs : 0 < s)
    (crit : A*t^6+t^3=2) :
    A*t^4+4*t+4/t^2 ≤ A*s^4+4*s+4/s^2 := by
  field_simp [ht.ne',hs.ne']
  have hp : 0 ≤ (s-t)^2 * (A*s^2*t^2*(s^2+2*s*t+3*t^2)) := by positivity
  have hq : 0 ≤ (s-t)^2 * (4*(2*s+t)) := by positivity
  -- Multiply by one more t to clear the denominator of the common tangent.
  apply le_of_mul_le_mul_left (a := t) _ ht
  nlinarith only [mul_nonneg hp ht.le,hq,
    show 4*s^2*(s-t)*(A*t^6+t^3-2)=0 by rw [show A*t^6+t^3-2=0 by linarith]; ring]

/-- The minimum ranges over the full continuous anisotropy interval. Squaring
the paper's C(R;b) takes the cube of the objective. -/
theorem tilt_minimum {b R : ℝ} (hb : 0 ≤ b) :
    ∃ u ∈ Ioc (0:ℝ) 1, (1+9*b*R^2)*u^2+u=2 ∧
      IsLeast ((fun z => (tiltObjective b R z)^3) '' Ioc (0:ℝ) 1)
        (1+tiltFactor u*b*R^2) := by
  let A := 1+9*b*R^2
  have ha : 0 < A := by dsimp [A]; positivity
  let f (x : ℝ) := A*x^2+x
  obtain ⟨u,hu,hcrit⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (show Continuous f by dsimp [f]; fun_prop).continuousOn
    (show (2:ℝ) ∈ Icc (f 0) (f 1) by
      dsimp [f,A]; constructor <;> nlinarith only [mul_nonneg hb (sq_nonneg R)])
  change A*u^2+u=2 at hcrit
  have up : 0 < u := hu.1.lt_of_ne (by rintro he; rw [←he] at hcrit; norm_num at hcrit)
  let t := u^((3:ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos up _
  have t3 : t^3=u := Real.rpow_inv_natCast_pow up.le (by decide : 3 ≠ 0)
  have tc : A*t^6+t^3=2 := by simpa only [show t^6=(t^3)^2 by ring,t3] using hcrit
  have cost (s : ℝ) (hs : 0 < s) : tiltObjective b R (s^2) = (A*s^4+4*s+4/s^2)/9 := by
    unfold tiltObjective A
    rw [Real.sqrt_sq hs.le]
    field_simp [hs.ne']; ring
  have opt : (tiltObjective b R (t^2))^3 = 1+tiltFactor u*b*R^2 := by
    have atmin : tiltObjective b R (t^2) = (u+2)/(3*t^2) := by
      rw [cost t ht]; field_simp [ht.ne']; nlinarith only [tc,t3]
    rw [atmin,tiltFactor]
    field_simp [ht.ne',show (2+u)≠0 by linarith]
    rw [show t^6 = u^2 by rw [←t3]; ring]
    dsimp [A] at hcrit
    linear_combination -(8+20*u-u^2)*hcrit
  have ht1 : t ≤ 1 := by
    by_contra! h
    have := one_lt_pow₀ h (by decide : 3≠0)
    linarith [hu.2]
  refine ⟨u,⟨up,hu.2⟩,hcrit,⟨t^2,⟨sq_pos_of_pos ht,by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]⟩,opt⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let s := Real.sqrt z
  have hs : 0 < s := Real.sqrt_pos.mpr hz.1
  have s2 : s^2=z := Real.sq_sqrt hz.1.le
  change 1+tiltFactor u*b*R^2 ≤ (tiltObjective b R z)^3
  rw [← opt,←s2,cost s hs,cost t ht]
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (tilt_min ha ht hs tc) (by norm_num)

private theorem variance_margin {r K A t R₀ R s : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (ht : 0 < t) (hR₀ : 0 ≤ R₀) (hR : R₀ ≤ R)
    (slope : 0 ≤ 4*r^2*K*t - 2*r*K - A^2*t)
    (start : 0 < 4*r^2*(1+K*R₀^2)*t - 2*r*(1+K*R₀^2+t^2)-A^2*R₀^2*t) :
    1+A*R*s < r*Real.sqrt (1+K*R^2)*(1+s^2) := by
  let Z := Real.sqrt (1+K*R^2)
  have hZ : 0 < Z := Real.sqrt_pos.mpr (by positivity)
  have zsq : Z^2 = 1+K*R^2 := Real.sq_sqrt (by positivity)
  have hmono := mul_nonneg slope (sub_nonneg.mpr (pow_le_pow_left₀ hR₀ hR 2))
  have tang := mul_nonneg (show 0 ≤ 2*r by positivity) (sq_nonneg (Z-t))
  have eq : 4*(r*Z)^2*t = 4*r^2*(1+K*R^2)*t := by rw [mul_pow,zsq]; ring
  have margin : 0 < (4*(r*Z)^2-4*r*Z-A^2*R^2)*t := by
    nlinarith only [start,hmono,tang,eq,show 2*r*Z^2=2*r*(1+K*R^2) by rw [zsq]]
  have h := pos_of_mul_pos_left margin ht.le
  apply lt_of_mul_lt_mul_left (a := 4*r*Z) _ (by positivity)
  change 4*r*Z*(1+A*R*s) < 4*r*Z*(r*Z*(1+s^2))
  nlinarith only [h,sq_nonneg (2*r*Z*s-A*R)]

/-- Both printed central large-tilt square completions, uniform in the
variance parameter. A is the nonnegative square root of its rational bound. -/
theorem core_variance_margins :
    (∀ R ≥ (0.30:ℝ), ∀ s : ℝ,
      1+Real.sqrt 1.20*R*s < 0.9836*Real.sqrt (1+R^2)*(1+s^2)) ∧
    (∀ R ≥ (0.42:ℝ), ∀ s : ℝ,
      1+Real.sqrt 1.36*R*s < 0.987*Real.sqrt (1+2.46*0.362*R^2)*(1+s^2)) := by
  constructor
  · intro R hR s
    simpa only [one_mul] using variance_margin (r := 0.9836) (K := 1) (A := Real.sqrt 1.20) (t := 1.044)
      (s := s) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  · intro R hR s
    exact variance_margin (t := 1.076) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

end Busemann
