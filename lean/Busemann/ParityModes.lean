/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Laguerre
public import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! # Even and odd Laguerre eigenmodes on both open half-lines -/

@[expose] public section
noncomputable section
namespace Busemann.Laguerre
open Polynomial Real Filter Topology Module

def extend (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := if x < 0 then c*f (-x) else f x

def signedOp (p : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  -(exp (|t|^p))/(p-1)*deriv (fun z : ℝ => |z|^(((2:ℕ):ℝ)-p)*exp (-(|z|^p))*deriv f z) t

private theorem transport (p c : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    signedOp p (extend c f) t = extend c (weightedOp p f) t := by
  rcases lt_or_gt_of_ne ht with h|h
  · have ext : extend c f =ᶠ[𝓝 t] fun y => c*f (-y) := by
      filter_upwards [gt_mem_nhds h] with y hy; simp [extend,hy]
    let F (y : ℝ) := y^(2-p)*exp (-(y^p))*deriv f y
    have ev : (fun y : ℝ => |y|^(2-p)*exp (-(|y|^p))*deriv (extend c f) y) =ᶠ[𝓝 t]
        fun y => (-c)*F (-y) := by
      filter_upwards [ext.deriv,gt_mem_nhds h] with y hd hy
      rw [hd,deriv_const_mul_field,deriv_comp_neg,abs_of_neg hy]
      unfold F; ring
    simp only [signedOp,Nat.cast_ofNat,extend,if_pos h,abs_of_neg h,ev.deriv_eq,deriv_const_mul_field,deriv_comp_neg]
    change _ = c * (-(exp ((-t)^p))/(p-1)*deriv F (-t))
    ring
  · have ext : extend c f =ᶠ[𝓝 t] f := by
      filter_upwards [lt_mem_nhds h] with y hy; simp [extend,hy.not_gt]
    have ev : (fun y : ℝ => |y|^(2-p)*exp (-(|y|^p))*deriv (extend c f) y) =ᶠ[𝓝 t]
        fun y : ℝ => y^(2-p)*exp (-(y^p))*deriv f y := by
      filter_upwards [ext.deriv,lt_mem_nhds h] with y hd hy; rw [hd,abs_of_pos hy]
    simp [signedOp,Nat.cast_ofNat,extend,h.not_gt,abs_of_pos h,ev.deriv_eq,weightedOp]

theorem polynomial_basis (α : ℝ) : ∃ b : Basis ℕ ℝ ℝ[X], ∀ n, b n = poly α n := by
  let S : Polynomial.Sequence ℝ := ⟨poly α,fun n => by
    rw [degree_eq_natDegree (monic_degree α n).1.ne_zero,(monic_degree α n).2]⟩
  have unit (i : ℕ) : IsUnit (S i).leadingCoeff := by
    change IsUnit (poly α i).leadingCoeff; rw [(monic_degree α i).1.leadingCoeff]; exact isUnit_one
  exact ⟨S.basis unit,fun i => S.basis_eq_self unit i⟩

/-- Monic Laguerre polynomial bases and the even and odd differential
eigenvalue equations for every p>1, at every nonzero real argument. -/
theorem laguerre_parity_spectrum {p : ℝ} (hp : 1 < p) :
    (∀ α : ℝ, ∃ b : Basis ℕ ℝ ℝ[X], ∀ n, b n = poly α n) ∧
    ∀ (n : ℕ) (t : ℝ), t ≠ 0 →
      signedOp p (extend 1 (mode p 0 n)) t =
        (p^2/(p-1)*n)*extend 1 (mode p 0 n) t ∧
      signedOp p (extend (-1) (mode p (p-1) n)) t =
        (p+p^2/(p-1)*n)*extend (-1) (mode p (p-1) n) t := by
  refine ⟨polynomial_basis,fun n t ht => ?_⟩
  have eigen (s c : ℝ) (sec : s=0 ∨ s=p-1) : signedOp p (extend c (mode p s n)) t =
      ((p*s+p^2*(n:ℝ))/(p-1))*extend c (mode p s n) t := by
    rw [transport p c _ ht]
    rcases lt_or_gt_of_ne ht with h|h
    · simp only [extend,if_pos h,weighted_eigenmode hp sec n (neg_pos.mpr h)]
      ring
    · simp only [extend,if_neg h.not_gt,weighted_eigenmode hp sec n h]
  constructor
  · convert eigen 0 1 (.inl rfl) using 1 <;> ring
  · convert eigen (p-1) (-1) (.inr rfl) using 1 <;>
      field_simp [show p-1≠0 by linarith] <;> ring

end Busemann.Laguerre
