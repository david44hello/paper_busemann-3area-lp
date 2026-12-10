/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Orthogonality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! # Orthogonality of distinct parity and degree on the full real line -/

@[expose] public section
noncomputable section
namespace Busemann.Laguerre
open MeasureTheory Real Set

def parityMode (p : ℝ) (odd : Bool) (n : ℕ) :=
  if odd then extend (-1) (mode p (p-1) n) else extend 1 (mode p 0 n)

private theorem same_parity {p : ℝ} (hp : 1 < p) {m n : ℕ} (hne : m ≠ n) (o : Bool) :
    ∫ t : ℝ, exp (-(|t|^p))*parityMode p o m t*parityMode p o n t = 0 := by
  let s := if o then p-1 else 0
  have hs : 0 ≤ s := by cases o <;> simp [s] <;> linarith
  let f (x : ℝ) := exp (-(x^p))*mode p s m x*mode p s n x
  have eq (t : ℝ) : exp (-(|t|^p))*parityMode p o m t*parityMode p o n t = f |t| := by
    by_cases ht : t<0 <;> cases o <;>
      simp [f,s,parityMode,extend,ht,abs_of_neg,abs_of_nonneg,le_of_not_gt] <;>
      first | rw [abs_of_neg ht] | rw [abs_of_nonneg (le_of_not_gt ht)]
    all_goals ring
  simp_rw [eq]
  rw [integral_comp_abs,show (∫ x in Ioi (0:ℝ), f x)=0 from halfline_orthogonality hp hs hne,mul_zero]

private theorem cross_parity {p : ℝ} (hp : 1 < p) (m n : ℕ) :
    ∫ t : ℝ, exp (-(|t|^p))*parityMode p false m t*parityMode p true n t = 0 := by
  let f (t : ℝ) := exp (-(|t|^p))*parityMode p false m t*parityMode p true n t
  have anti (t : ℝ) : f (-t) = -f t := by
    rcases lt_trichotomy t 0 with h|h|h
    · have hh : ¬ -t<0 := by linarith
      simp [f,parityMode,extend,h,hh,abs_neg]
    · subst t
      simp [f,parityMode,extend,mode,Real.zero_rpow (show p-1≠0 by linarith)]
    · have hh : -t<0 := by linarith
      simp [f,parityMode,extend,h.not_gt,hh,abs_neg]
  have e := integral_neg_eq_self (μ := (volume : Measure ℝ)) f
  simp_rw [anti,integral_neg] at e
  change (∫ t, f t) = 0
  linarith

/-- Orthogonality of actual full-line modes under the paper's weight. Multiplying the
weight by the positive normalization constant leaves these zero pairings unchanged. -/
theorem mode_orthogonality {p : ℝ} (hp : 1 < p) (a b : Bool) (m n : ℕ)
    (different : (a,m) ≠ (b,n)) :
    ∫ t : ℝ, exp (-(|t|^p))*parityMode p a m t*parityMode p b n t = 0 := by
  cases a <;> cases b
  · exact same_parity hp (fun eq : m=n => different (congrArg (Prod.mk false) eq)) false
  · exact cross_parity hp m n
  · convert cross_parity hp n m using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by ring
  · exact same_parity hp (fun eq : m=n => different (congrArg (Prod.mk true) eq)) true

end Busemann.Laguerre
