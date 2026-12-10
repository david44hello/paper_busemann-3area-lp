/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

/-! # Polynomial Laguerre modes of the Lp weighted differential operator -/

@[expose] public section
noncomputable section
namespace Busemann.Laguerre
open Polynomial Real Filter Topology

def op (α : ℝ) (P : ℝ[X]) := X*P.derivative.derivative+(C (α+1)-X)*P.derivative

def raise (α : ℝ) (n : ℕ) (P : ℝ[X]) :=
  X*P - (C ((n:ℝ)+α+1)*P+X*P.derivative)

/-- Monic normalization of the generalized Laguerre polynomial. -/
def poly (α : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => raise α n (poly α n)

private theorem commutator (α : ℝ) (n : ℕ) (P : ℝ[X]) :
    op α (raise α n P) = raise α n (op α P) - raise α n P - C (n:ℝ)*P - op α P := by
  simp [op,raise,derivative_mul,derivative_add,derivative_sub,map_add]
  ring

theorem eigenpoly (α : ℝ) (n : ℕ) : op α (poly α n) = -C (n:ℝ)*poly α n := by
  induction n with
  | zero => simp [poly,op]
  | succ n ih =>
    rw [poly,commutator,ih]
    simp [raise,derivative_mul,map_add]; ring

theorem monic_degree (α : ℝ) (n : ℕ) : (poly α n).Monic ∧ (poly α n).natDegree = n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    let P := poly α n
    have hP : P ≠ 0 := ih.1.ne_zero
    have deg : P.natDegree=n := ih.2
    have der : (X*P.derivative).natDegree ≤ n := by
      by_cases hd : P.derivative=0
      · simp [hd]
      rw [natDegree_X_mul hd]
      have np : n ≠ 0 := by
        intro e
        have : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (deg.trans e)
        exact hd (this ▸ derivative_C)
      have d := natDegree_derivative_le P
      omega
    have small : (C ((n:ℝ)+α+1)*P+X*P.derivative).natDegree < (X*P).natDegree := by
      rw [natDegree_X_mul hP]
      apply lt_of_le_of_lt (natDegree_add_le ..)
      exact (max_le ((natDegree_C_mul_le ..).trans deg.le) der).trans_lt (by omega)
    exact ⟨(monic_X.mul ih.1).sub_of_left (degree_lt_degree small),
      (natDegree_sub_eq_left_of_natDegree_lt small).trans (by rw [natDegree_X_mul hP,deg])⟩

/-- On a positive half-line this is exactly minus the weighted flux
derivative in the paper, multiplied by exp(t^p)/(p-1). -/
def weightedOp (p : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  -(exp (t^p))/(p-1) * deriv (fun y : ℝ => y^(((2:ℕ):ℝ)-p)*exp (-(y^p))*deriv f y) t

def mode (p s : ℝ) (n : ℕ) (t : ℝ) :=
  t^s * (poly ((((2:ℕ):ℝ)*s+1)/p-1) n).eval (t^p)

private theorem mode_deriv {p s t : ℝ} (ht : 0 < t) (P : ℝ[X]) :
    HasDerivAt (fun z : ℝ => z^s*P.eval (z^p))
      (t^(s-1)*(s*P.eval (t^p)+p*t^p*P.derivative.eval (t^p))) t := by
  have dr (a : ℝ) := Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')
  have dh := (dr s).fun_mul ((P.hasDerivAt _).comp t (dr p))
  have shift : t^(s-1)*t^p = t^s*t^(p-1) := by
    rw [←Real.rpow_add ht,←Real.rpow_add ht]; congr 1; ring
  convert dh using 1
  · rfl
  change t^(s-1)*(s*P.eval (t^p)+p*t^p*P.derivative.eval (t^p)) = _
  simp only [Function.comp_apply]
  linear_combination p*(P.derivative.eval (t^p))*shift

theorem weighted_eigenmode {p : ℝ} (hp : 1 < p) {s : ℝ} (sector : s=0 ∨ s=p-1)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    weightedOp p (mode p s n) t =
      ((p*s+p^2*(n:ℝ))/(p-1))*mode p s n t := by
  let α := (2*s+1)/p-1
  let P := poly α n
  let H := C s*P + C p*X*P.derivative
  let x := t^p
  have hpow (v : ℝ) := Real.hasDerivAt_rpow_const (p := v) (Or.inl ht.ne')
  have flux : (fun y : ℝ => y^(2-p)*exp (-(y^p))*deriv (mode p s n) y) =ᶠ[𝓝 t]
      fun y : ℝ => exp (-(y^p))*(y^(s+1-p)*H.eval (y^p)) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    rw [show deriv (mode p s n) y = _ from (mode_deriv (s := s) (p := p) hy P).deriv]
    simp only [H,eval_add,eval_mul,eval_C,eval_X]
    have e : y^(2-p)*y^(s-1)=y^(s+1-p) := by rw [←Real.rpow_add hy]; congr 1; ring
    linear_combination exp (-(y^p))*(s*P.eval (y^p)+p*y^p*P.derivative.eval (y^p))*e
  have hder := ((hpow p).fun_neg.exp).fun_mul (mode_deriv (p := p) (s := s+1-p) ht H)
  unfold weightedOp
  norm_num only [Nat.cast_ofNat]
  rw [flux.deriv_eq,hder.deriv]
  have hfactor : t^(s+1-p)*t^(p-1)=t^s := by rw [←Real.rpow_add ht]; congr 1; ring
  have hfactor' : t^(s+1-p-1)*x=t^s := by dsimp [x]; rw [←Real.rpow_add ht]; congr 1; ring
  have cancel : s*(s+1-p)=0 := by rcases sector with h|h <;> rw [h] <;> ring
  have e := congrArg (fun Q : ℝ[X] => Q.eval x) (eigenpoly α n)
  change (op α P).eval x = (-C (n:ℝ)*P).eval x at e
  simp [op,α] at e
  field_simp [show p≠0 by linarith] at e
  change _ = _*(t^s*P.eval x)
  simp only [H,eval_add,eval_mul,eval_C,eval_X,derivative_add,derivative_mul,
    derivative_C,derivative_X,zero_mul,add_zero,mul_one,zero_add,mul_zero,exp_neg,neg_mul]
  field_simp [ne_of_gt (exp_pos _),show p-1≠0 by linarith]
  dsimp [x] at hfactor' e ⊢
  -- Normalize both radial powers at t^s before using the polynomial equation.
  linear_combination -p*(t^s)*e +
    p*(s*(P.eval (t^p))+p*t^p*(P.derivative.eval (t^p)))*hfactor -
    ((s+1-p)*p*(P.derivative.eval (t^p)) +
      p*(s*(P.derivative.eval (t^p))+p*(P.derivative.eval (t^p))+p*t^p*(P.derivative.derivative.eval (t^p))))*hfactor' -
    t^(s+1-p-1)*(P.eval (t^p))*cancel

end Busemann.Laguerre
