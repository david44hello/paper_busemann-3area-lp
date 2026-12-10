/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Choi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Exact coordinate moments of normalized surface area on the two-sphere

The height coordinate t has constant area density and longitude has uniform
angle. Averaging independent coordinate reflections lets us use 0 ≤ t ≤ 1
and 0 ≤ θ ≤ π for the parametrization. -/

@[expose] public section
noncomputable section
namespace Busemann.Spherical
open Real MeasureTheory Set Finset
open scoped Interval

def mono (a b c : ℕ) (x : V3) := x 0 ^ a * x 1 ^ b * x 2 ^ c

private theorem point_cont (s : Fin 3 → Bool) : Continuous (fun q : ℝ × ℝ => point s q.1 q.2) := by
  apply continuous_pi; intro i
  fin_cases i <;> simp [point] <;> fun_prop

private theorem sample_cont {f : V3 → ℝ} (h : Continuous f) :
    Continuous (fun q : ℝ × ℝ => sample f q.1 q.2) := by
  unfold sample
  exact (continuous_finsetSum _ fun s _ => h.comp (point_cont s)).div_const _

private theorem longitude_cont {f : V3 → ℝ} (h : Continuous f) : Continuous (longitude f) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := sample f) (μ := volume) (sample_cont h) 0 π).div_const _

theorem mean_add {f g : V3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) = mean f + mean g := by
  have e (t θ) : sample (fun x => f x+g x) t θ = sample f t θ+sample g t θ := by
    simp [sample,sum_add_distrib,add_div]
  have intg {F : V3 → ℝ} (h : Continuous F) (t : ℝ) : IntervalIntegrable (sample F t) volume 0 π :=
    ((sample_cont h).comp (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => (t,θ)))).intervalIntegrable ..
  have el (t) : longitude (fun x => f x+g x) t = longitude f t + longitude g t := by
    simp only [longitude,e,intervalIntegral.integral_add (intg hf t) (intg hg t),add_div]
  simp only [mean,el,intervalIntegral.integral_add (longitude_cont hf |>.intervalIntegrable ..)
    (longitude_cont hg |>.intervalIntegrable ..)]

theorem mean_mul (r : ℝ) (f : V3 → ℝ) : mean (fun x => r*f x) = r*mean f := by
  have es (t θ) : sample (fun x => r*f x) t θ = r*sample f t θ := by simp [sample,←mul_sum,mul_div_assoc]
  have el (t) : longitude (fun x => r*f x) t = r*longitude f t := by
    simp only [longitude,es,intervalIntegral.integral_const_mul,mul_div_assoc]
  simp only [mean,el,intervalIntegral.integral_const_mul]

def latData : ℕ → ℕ → ℝ
  | 0,n => 1/(n+1)
  | m+1,n => latData m n - latData m (n+2)

def lonData (a b : ℕ) : ℝ := match b with
  | 0 => ∏ i ∈ range a, (2*(i:ℝ)+1)/(2*i+2)
  | b+1 => lonData a b - lonData (a+1) b

private theorem lat_integral (m n : ℕ) :
    (∫ t in (0:ℝ)..1, (1-t^2)^m*t^n) = latData m n := by
  induction m generalizing n with
  | zero => simp [latData,integral_pow]
  | succ m ih =>
    have e (t : ℝ) : (1-t^2)^(m+1)*t^n=(1-t^2)^m*t^n-(1-t^2)^m*t^(n+2) := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub,ih,ih,latData]
    all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem lon_integral (a b : ℕ) :
    (∫ θ in 0..π, sin θ^(2*a)*cos θ^(2*b))/π = lonData a b := by
  induction b generalizing a with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,mul_one,lonData,integral_sin_pow_even]
    field_simp
  | succ b ih =>
    have e (θ : ℝ) : sin θ^(2*a)*cos θ^(2*(b+1)) =
        sin θ^(2*a)*cos θ^(2*b)-sin θ^(2*(a+1))*cos θ^(2*b) := by
      rw [show 2*(b+1)=2*b+2 by omega,show 2*(a+1)=2*a+2 by omega,pow_add,pow_add]
      nlinarith only [show sin θ^(2*a)*cos θ^(2*b)*(sin θ^2+cos θ^2)=sin θ^(2*a)*cos θ^(2*b) by rw [sin_sq_add_cos_sq]; ring]
    simp_rw [e]
    rw [intervalIntegral.integral_sub,sub_div,ih,ih,lonData]
    all_goals apply Continuous.intervalIntegrable; fun_prop

private def signSum (a b c : ℕ) :=
  (1+(-1:ℝ)^a)*(1+(-1:ℝ)^b)*(1+(-1:ℝ)^c)/8

private theorem sample_mono (a b c : ℕ) (t θ : ℝ) :
    sample (mono a b c) t θ = signSum a b c *
      ((sqrt (1-t^2)*sin θ)^a*(sqrt (1-t^2)*cos θ)^b*t^c) := by
  let degree : Fin 3 → ℕ := ![a,b,c]
  let g (i : Fin 3) (v : Bool) := sgn v ^ degree i
  have signprod : ∑ s : Fin 3 → Bool, ∏ i, g i (s i) = ∏ i, ∑ v : Bool, g i v := by
    simpa only [Fintype.piFinset_univ] using sum_prod_piFinset (ι := Fin 3) (univ : Finset Bool) g
  have term (s : Fin 3 → Bool) : mono a b c (point s t θ) =
      (∏ i, g i (s i))*((sqrt (1-t^2)*sin θ)^a*(sqrt (1-t^2)*cos θ)^b*t^c) := by
    simp [mono,point,Fin.prod_univ_three,g,degree,mul_pow]; ring
  simp only [sample,term,←sum_mul,signprod]
  simp [Fin.prod_univ_three,g,degree,Fintype.sum_bool,sgn,signSum] <;> ring

theorem mean_even_mono (a b c : ℕ) :
    mean (mono (2*a) (2*b) (2*c)) = latData (a+b) (2*c)*lonData a b := by
  have es {t : ℝ} (ht : t ∈ Set.uIcc (0:ℝ) 1) (θ : ℝ) :
      sample (mono (2*a) (2*b) (2*c)) t θ =
        ((1-t^2)^(a+b)*t^(2*c))*(sin θ^(2*a)*cos θ^(2*b)) := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith [ht.1])]
    rw [sample_mono]
    simp [signSum,mul_pow,pow_mul,pow_add,Real.sq_sqrt h] <;> ring
  have el {t : ℝ} (ht : t ∈ Set.uIcc (0:ℝ) 1) : longitude (mono (2*a) (2*b) (2*c)) t =
      ((1-t^2)^(a+b)*t^(2*c))*lonData a b := by
    simp only [longitude,es ht,intervalIntegral.integral_const_mul,mul_div_assoc,lon_integral]
  rw [mean,intervalIntegral.integral_congr (fun t ht => el ht),intervalIntegral.integral_mul_const,lat_integral]

theorem mean_odd_mono {a b c : ℕ} (odd : Odd a ∨ Odd b ∨ Odd c) : mean (mono a b c) = 0 := by
  have h : signSum a b c = 0 := by
    rcases odd with h|h|h <;> simp [signSum,h.neg_one_pow]
  simp [mean,longitude,sample_mono,h]

end Busemann.Spherical
