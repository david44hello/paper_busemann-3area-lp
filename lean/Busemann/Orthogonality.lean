/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.ParityModes
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! # Orthogonality for the exponential Lp weight

The moment recurrence gives integration by parts for every polynomial, so
no choice of boundary realization of a singular differential operator enters
the calculation. -/

@[expose] public section
noncomputable section
namespace Busemann.Laguerre
open Set Polynomial Real MeasureTheory

def density (p s : ℝ) (P : ℝ[X]) (x : ℝ) :=
  x^(2*s)*exp (-(x^p))*P.eval (x^p)
def weightedIntegral (p s : ℝ) (P : ℝ[X]) := ∫ x in Ioi (0:ℝ), density p s P x

private theorem mono_density {p s : ℝ} {x : ℝ} (hx : x ∈ Ioi (0:ℝ)) (a : ℝ) (n : ℕ) :
    density p s (monomial n a) x = a*(x^(2*s+p*n)*exp (-(x^p))) := by
  rw [density,eval_monomial,Real.rpow_add hx,Real.rpow_mul hx.le p (n:ℝ),Real.rpow_natCast]
  ring

theorem density_integrable {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (P : ℝ[X]) :
    IntegrableOn (density p s P) (Ioi (0:ℝ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    apply (ih.add jh).congr_fun _ measurableSet_Ioi
    intro x hx; simp [density,mul_add]
  | monomial n a =>
    have hg : IntegrableOn (fun x : ℝ => a*(x^(2*s+p*n)*exp (-(x^p)))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_rpow (s := 2*s+p*n)
        (by nlinarith only [hs,mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)]) hp).const_mul a
    apply hg.congr_fun _ measurableSet_Ioi
    intro x hx; exact (mono_density hx a n).symm

private theorem integral_add {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (P Q : ℝ[X]) :
    weightedIntegral p s (P+Q)=weightedIntegral p s P+weightedIntegral p s Q := by
  simp only [weightedIntegral,density,eval_add,mul_add]
  exact MeasureTheory.integral_add (density_integrable hp hs P) (density_integrable hp hs Q)

private theorem integral_scale (p s a : ℝ) (P : ℝ[X]) :
    weightedIntegral p s (C a*P) = a*weightedIntegral p s P := by
  have e (x : ℝ) : density p s (C a*P) x = a*density p s P x := by simp [density]; ring
  simp only [weightedIntegral,e,integral_const_mul]

private theorem integral_monomial {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (a : ℝ) (n : ℕ) :
    weightedIntegral p s (monomial n a) = a/p*Gamma ((2*s+1)/p+n) := by
  rw [weightedIntegral,setIntegral_congr_fun measurableSet_Ioi (fun x hx => mono_density hx a n),
    integral_const_mul,integral_rpow_mul_exp_neg_rpow hp (by
      nlinarith only [hs,mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)])]
  rw [show (2*s+p*n+1)/p = (2*s+1)/p+n by field_simp; ring]
  ring

private def divergence (β : ℝ) (P : ℝ[X]) := X*P.derivative + (C β-X)*P

private theorem integrate_divergence {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (P : ℝ[X]) :
    weightedIntegral p s (divergence ((2*s+1)/p) P) = 0 := by
  let β := (2*s+1)/p
  have hβ : 0 < β := div_pos (by linarith) hp
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    rw [show divergence ((2*s+1)/p) (P+Q) = divergence β P+divergence β Q by
      simp [divergence,β,derivative_add,mul_add]; ring,integral_add hp hs,ih,jh,add_zero]
  | monomial n a =>
    have e : divergence β (monomial n a) =
        monomial n (a*(n+β)) + monomial (n+1) (-a) := by
      cases n with
      | zero => simp [divergence,monomial_zero_left,←C_mul_X_eq_monomial]; ring
      | succ n =>
        simp only [divergence,derivative_monomial_succ,sub_mul]
        simp only [←C_mul_X_pow_eq_monomial,Nat.cast_succ,map_mul,map_add,map_neg,pow_succ]
        ring
    change weightedIntegral p s (divergence β (monomial n a))=0
    rw [e,integral_add hp hs,integral_monomial hp hs,integral_monomial hp hs]
    change a*(n+β)/p*Gamma (β+n) + -a/p*Gamma (β+(n+1:ℕ))=0
    rw [Nat.cast_succ,←add_assoc,Gamma_add_one (show β+n≠0 by positivity)]
    ring

/-- Distinct degrees are orthogonal in the actual half-line integrals of
both parity sectors, with the paper's exponential weight. -/
theorem halfline_orthogonality {p : ℝ} (hp : 1 < p) {s : ℝ} (hs : 0 ≤ s)
    {m n : ℕ} (hne : m ≠ n) :
    ∫ t in Ioi (0:ℝ), exp (-(t^p))*mode p s m t*mode p s n t = 0 := by
  let β := (2*s+1)/p
  let P := poly (β-1) m
  let Q := poly (β-1) n
  have algebra : divergence β (P*Q.derivative-Q*P.derivative) =
      P*op (β-1) Q-Q*op (β-1) P := by
    simp [divergence,op,derivative_mul,derivative_sub]; ring
  have h := integrate_divergence (p := p) (zero_lt_one.trans hp) hs (P*Q.derivative-Q*P.derivative)
  change weightedIntegral p s (divergence β _) = 0 at h
  rw [algebra,show op (β-1) Q = -C (n:ℝ)*Q from eigenpoly _ _,
    show op (β-1) P = -C (m:ℝ)*P from eigenpoly _ _] at h
  have e : P*(-C (n:ℝ)*Q)-Q*(-C (m:ℝ)*P) = C ((m:ℝ)-n)*(P*Q) := by rw [map_sub]; ring
  rw [e,integral_scale] at h
  have nz : (m:ℝ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply Eq.trans _ ((mul_eq_zero.mp h).resolve_left nz)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp [mode,weightedIntegral,density,P,Q,β]
  rw [show 2*s=s+s by ring,Real.rpow_add ht]
  simp [eval_mul]; ring

end Busemann.Laguerre
