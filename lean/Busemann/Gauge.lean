/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! # The singular Schur energy and the second derivative of a sheared norm slice -/

@[expose] public section
noncomputable section
namespace Busemann
open Matrix Finset Polynomial Filter Topology
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If the mixed block factors through the semidefinite tangential Hessian A,
the minimal normal block has energy (Gv)ᵀ A (Gv), including when A is singular. -/
theorem singular_schur_energy (A : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (H : Matrix κ κ ℝ)
    (hA : A.PosSemidef) :
    (∀ (u : ι → ℝ) (v : κ → ℝ), 0 ≤ u ⬝ᵥ (A *ᵥ u) +
      2*(u ⬝ᵥ (A *ᵥ (G *ᵥ v))) + v ⬝ᵥ (H *ᵥ v)) ↔
    ∀ v : κ → ℝ, (G *ᵥ v) ⬝ᵥ (A *ᵥ (G *ᵥ v)) ≤ v ⬝ᵥ (H *ᵥ v) := by
  have sym : Aᵀ=A := by ext i j; simpa only [Matrix.conjTranspose_apply,star_trivial,transpose_apply] using congrFun (congrFun hA.isHermitian.eq i) j
  constructor
  · intro h v
    have H := h (-(G *ᵥ v)) v
    simp only [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] at H
    linarith
  · intro h u v
    have H := hA.dotProduct_mulVec_nonneg (u + G *ᵥ v)
    have e := dotProduct_transpose_mulVec A (G *ᵥ v) u
    rw [sym] at e
    simp only [star_trivial,mulVec_add,add_dotProduct,dotProduct_add] at H
    linarith [h v]

/-- The two-dimensional Cauchy–Binet formula with ordered normal indices. -/
theorem mixed_minor_sum (M B : Matrix κ ι ℝ) (i j : ι) :
    2*((Mᵀ * B) i i * (Mᵀ * B) j j - (Mᵀ * B) i j * (Mᵀ * B) j i) =
      ∑ a, ∑ b, (M a i*M b j-M a j*M b i)*(B a i*B b j-B a j*B b i) := by
  have expand (a b) :
      (M a i*M b j-M a j*M b i)*(B a i*B b j-B a j*B b i) =
      M a i*B a i*(M b j*B b j) - M a i*B a j*(M b j*B b i) -
        M a j*B a i*(M b i*B b j) + M a j*B a j*(M b i*B b i) := by ring
  simp_rw [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
  simp only [Matrix.mul_apply,transpose_apply]
  ring

variable [DecidableEq ι]
abbrev IndexPair (ι : Type*) [Fintype ι] := ↥((univ : Finset ι).powersetCard 2)

def pairEntry (s : IndexPair ι) (j : Fin 2) : ι :=
  ((Fintype.equivFinOfCardEq (by simpa using (mem_powersetCard.mp s.property).2 :
    Fintype.card s.val = 2)).symm j).val

def shearMinorSum (M B : Matrix κ ι ℝ) : ℝ :=
  ∑ s : IndexPair ι, ∑ a, ∑ b,
    (M a (pairEntry s 0)*M b (pairEntry s 1)-M a (pairEntry s 1)*M b (pairEntry s 0))*
    (B a (pairEntry s 0)*B b (pairEntry s 1)-B a (pairEntry s 1)*B b (pairEntry s 0))

/-- Genuine second derivative at the origin of the absolute determinant of
the sheared slice. Both normal-index orders occur in the minor sum. -/
theorem shear_second_variation (M B : Matrix κ ι ℝ) :
    deriv (deriv (fun t : ℝ => |(1 + t • (Mᵀ*B)).det|)) 0 = shearMinorSum M B := by
  let D := Mᵀ*B
  let p : ℝ[X] := (1 + (X : ℝ[X]) • D.map C).det
  have ev (t : ℝ) : p.eval t = (1 + t • D).det := by
    dsimp [p]
    rw [← coe_evalRingHom,RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,apply_ite]
    ring
  have p0 : p.eval 0=1 := by simp [ev]
  have near : (fun t : ℝ => |(1+t • D).det|) =ᶠ[𝓝 0] fun t => p.eval t := by
    have pos := p.continuous.continuousAt.eventually (Ioi_mem_nhds (show 0 < p.eval 0 by rw [p0]; norm_num))
    filter_upwards [pos] with t ht
    rw [← ev,abs_of_pos ht]
  change deriv (deriv (fun t : ℝ => |(1+t • D).det|)) 0 = _
  rw [near.deriv.deriv_eq]
  rw [show deriv (fun t : ℝ => p.eval t) = (fun t => p.derivative.eval t) from funext fun _ => p.deriv,
    p.derivative.deriv,←coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.zero_add,Nat.reduceAdd,mul_one]
  have coeff := coeff_det_one_add_X_smul_eq_sum_minors D 2
  change p.coeff 2 = _ at coeff
  rw [coeff,←sum_attach]
  unfold shearMinorSum
  rw [sum_mul]
  apply sum_congr rfl
  intro s _
  let e : Fin 2 ≃ s.val := (Fintype.equivFinOfCardEq (by simpa using (mem_powersetCard.mp s.property).2)).symm
  rw [← det_submatrix_equiv_self e]
  simp only [det_fin_two,Matrix.submatrix_apply,Function.comp_apply]
  exact (mul_comm _ (2:ℝ)).trans (mixed_minor_sum M B (pairEntry s 0) (pairEntry s 1))

end Busemann
