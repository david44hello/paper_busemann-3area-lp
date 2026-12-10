/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.ModeIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Orthogonal tensor-product modes for every dimension and p>1 -/

@[expose] public section
noncomputable section
namespace Busemann.Laguerre
open Set Polynomial Real MeasureTheory Filter Finset Function
variable {k : ℕ}

def tensorMode (p : ℝ) (o : Fin k → Bool) (n : Fin k → ℕ) (x : Fin k → ℝ) :=
  ∏ i, parityMode p (o i) (n i) (x i)

def tensorOp (p : ℝ) (F : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :=
  ∑ i, signedOp p (fun t => F (update x i t)) (x i)

def tensorPairing (p : ℝ) (f g : (Fin k → ℝ) → ℝ) :=
  ∫ x : (Fin k → ℝ), (∏ i, exp (-(|x i|^p)))*f x*g x

private theorem scalar_norm_pos {p : ℝ} (hp : 1 < p) (o : Bool) (n : ℕ) :
    0 < ∫ t : ℝ, exp (-(|t|^p))*parityMode p o n t*parityMode p o n t := by
  let s := if o then p-1 else 0
  have hs : 0 ≤ s := by cases o <;> simp [s] <;> linarith
  let P := poly ((2*s+1)/p-1) n
  let f (x : ℝ) := exp (-(x^p))*mode p s n x*mode p s n x
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : density p s (P*P) x = f x := by
    simp only [density,f,mode,P,eval_mul,show 2*s=s+s by ring,Real.rpow_add hx]; ring
  have hi : IntegrableOn f (Ioi 0) :=
    (density_integrable (zero_lt_one.trans hp) hs (P*P)).congr_fun hd measurableSet_Ioi
  have eq (t : ℝ) : exp (-(|t|^p))*parityMode p o n t*parityMode p o n t = f |t| := by
    by_cases ht : t<0 <;> cases o <;>
      simp [f,s,parityMode,extend,ht,abs_of_neg,abs_of_nonneg,le_of_not_gt] <;>
      first | rw [abs_of_neg ht] | rw [abs_of_nonneg (le_of_not_gt ht)]
    all_goals ring
  simp_rw [eq]
  rw [integral_comp_abs]
  apply mul_pos (by norm_num)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => by
    dsimp [f]; nlinarith only [mul_nonneg (exp_pos (-(t^p))).le (sq_nonneg (mode p s n t))]) hi).mpr
  obtain ⟨z,hz,hP⟩ : ∃ z : ℝ, 0 < z ∧ P.eval z ≠ 0 := by
    by_contra! h
    exact (Set.Ioi_infinite (0:ℝ)).not_finite
      ((finite_setOfPred_isRoot (monic_degree _ n).1.ne_zero).subset (fun z hz => h z hz))
  let t := z^(1/p)
  have tp : 0 < t := rpow_pos_of_pos hz _
  have tz : t^p=z := by dsimp [t]; rw [←rpow_mul hz.le,one_div_mul_cancel (by linarith),rpow_one]
  let U := Ioi (0:ℝ) ∩ {y : ℝ | P.eval (y^p) ≠ 0}
  have hc : Continuous (fun y : ℝ => P.eval (y^p)) := P.continuous.comp (continuous_rpow_const (by linarith))
  have hU : IsOpen U := isOpen_Ioi.inter (isOpen_ne_fun hc continuous_const)
  have point : U.Nonempty := ⟨t,tp,by change P.eval (t^p)≠0; rwa [tz]⟩
  apply (hU.measure_pos volume point).trans_le (measure_mono _)
  intro y hy
  have hy' : mode p s n y ≠ 0 := mul_ne_zero (rpow_pos_of_pos hy.1 _).ne' hy.2
  exact ⟨mul_ne_zero (mul_ne_zero (exp_pos _).ne' hy') hy',hy.1⟩

private theorem signedOp_scale (p c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    signedOp p (fun z => c*f z) t = c*signedOp p f t := by
  have e (z : ℝ) : |z|^(2-p)*exp (-(|z|^p))*deriv (fun u => c*f u) z =
      c*(|z|^(2-p)*exp (-(|z|^p))*deriv f z) := by rw [deriv_const_mul_field]; ring
  unfold signedOp
  norm_num only [Nat.cast_ofNat]
  rw [show (fun z : ℝ => |z|^(2-p)*exp (-(|z|^p))*deriv (fun u => c*f u) z) = _ from funext e,
    deriv_const_mul_field]
  ring

private theorem tensor_pair_eq (p : ℝ) (a b : Fin k → Bool) (m n : Fin k → ℕ) :
    tensorPairing p (tensorMode p a m) (tensorMode p b n) = ∏ i,
      (∫ t : ℝ, exp (-(|t|^p))*parityMode p (a i) (m i) t*parityMode p (b i) (n i) t) := by
  unfold tensorPairing tensorMode
  simp_rw [←prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
    (fun i (t : ℝ) => exp (-(|t|^p))*parityMode p (a i) (m i) t*parityMode p (b i) (n i) t)

/-- All mode multi-indices give genuine nonzero orthogonal vectors for the
product weight. Away from the coordinate hyperplanes, their eigenvalues add. -/
theorem tensor_laguerre_modes {p : ℝ} (hp : 1 < p) (o : Fin k → Bool) (n : Fin k → ℕ) :
    (∀ x : Fin k → ℝ, (∀ i, x i ≠ 0) →
      tensorOp p (tensorMode p o n) x =
        (∑ i, ((if o i then p else 0) + p^2/(p-1)*n i))*tensorMode p o n x) ∧
    0 < tensorPairing p (tensorMode p o n) (tensorMode p o n) ∧
    ∀ (a : Fin k → Bool) (m : Fin k → ℕ), (∃ i, (a i,m i) ≠ (o i,n i)) →
      tensorPairing p (tensorMode p a m) (tensorMode p o n) = 0 := by
  refine ⟨?_,by rw [tensor_pair_eq]; exact prod_pos fun i _ => scalar_norm_pos hp (o i) (n i),?_⟩
  · intro x hx
    rw [tensorOp,sum_mul]
    apply sum_congr rfl
    intro i _
    let C := ∏ j ∈ univ.erase i, parityMode p (o j) (n j) (x j)
    have ev (t : ℝ) : tensorMode p o n (update x i t) = C * parityMode p (o i) (n i) t := by
      unfold tensorMode
      rw [←prod_erase_mul _ _ (mem_univ i),update_self]
      congr 1
      apply prod_congr rfl; intro j hj
      rw [update_of_ne (ne_of_mem_erase hj)]
    rw [show (fun t => tensorMode p o n (update x i t)) = _ from funext ev,signedOp_scale]
    rw [show tensorMode p o n x=C*parityMode p (o i) (n i) (x i) from
      (prod_erase_mul _ _ (mem_univ i)).symm]
    have pair := (laguerre_parity_spectrum hp).2 (n i) (x i) (hx i)
    cases hi : o i <;> simp only [parityMode,hi,Bool.false_eq_true,if_false,if_true] <;>
      first | rw [pair.1]; ring | rw [pair.2]; ring
  · rintro a m ⟨i,hi⟩
    rw [tensor_pair_eq]
    exact prod_eq_zero (mem_univ i) (mode_orthogonality hp _ _ _ _ hi)

end Busemann.Laguerre
