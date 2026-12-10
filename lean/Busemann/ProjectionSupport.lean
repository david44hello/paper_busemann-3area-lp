/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Strict Busemann support at a contractively complemented norm slice -/

@[expose] public section
noncomputable section
namespace Busemann
open MeasureTheory Set Metric

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]

/-- A contractive projection onto an isometric copy strictly decreases the
norm off the copy. The entire ambient norm may be nonsmooth. -/
theorem strict_projection (ι : E →ₗᵢ[ℝ] X) (P : X →L[ℝ] E) (fix : ∀ x, P (ι x) = x)
    (contract : ∀ z, ‖P z‖ ≤ ‖z‖) {z : X} (outside : z ≠ ι (P z)) : ‖P z‖ < ‖z‖ := by
  refine (contract z).lt_of_ne ?_
  intro eq
  have hm := (norm_midpoint_lt_iff (show ‖z‖ = ‖ι (P z)‖ by rw [ι.norm_map,eq])).mpr outside
  have p : P ((1/2:ℝ) • (z+ι (P z))) = P z := by
    rw [map_smul,map_add,fix,← two_smul ℝ,smul_smul]
    norm_num
  have h := contract ((1/2:ℝ) • (z+ι (P z)))
  rw [p,eq] at h
  exact h.not_gt hm

/-- The intrinsic unit ball in graph coordinates for the tilt R T. -/
def graphBall (ι : E →ₗᵢ[ℝ] X) (T : E →L[ℝ] X) (R : ℝ) :=
  {x : E | ‖ι x + R • T x‖ ≤ 1}

/-- Strict support of the normalized Busemann density for every nonzero
graph over a 1-complemented plane, of arbitrary rank. A Haar measure on the
coordinate space gives its ordinary volume. The proof works for every
locally finite measure positive on nonempty open sets. -/
theorem one_complemented_strict_support [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (ι : E →ₗᵢ[ℝ] X) (P : X →L[ℝ] E) (fix : ∀ x, P (ι x) = x) (contract : ∀ z, ‖P z‖ ≤ ‖z‖)
    (T : E →L[ℝ] X) (kernel : ∀ x, P (T x) = 0) (nonzero : T ≠ 0) {R : ℝ} (hR : R ≠ 0) :
    0 < μ.real (graphBall ι T R) ∧
      1 < μ.real (closedBall (0:E) 1) / μ.real (graphBall ι T R) := by
  let G : E →L[ℝ] X := ι.toContinuousLinearMap + R • T
  have leftInv (x : E) : P (G x) = x := by simp [G,fix,kernel]
  have dom (x) : ‖x‖ ≤ ‖G x‖ := by simpa only [leftInv] using contract (G x)
  let K := graphBall ι T R
  have sub : K ⊆ closedBall (0:E) 1 := fun x hx => by
    simpa [mem_closedBall] using (dom x).trans hx
  have fin := (isCompact_closedBall (0:E) 1).measure_ne_top (μ := μ)
  have finK := measure_ne_top_of_subset sub fin
  have clK : IsClosed K := isClosed_le G.continuous.norm continuous_const
  have posK : 0 < μ.real K := by
    apply ENNReal.toReal_pos _ finK
    exact (lt_of_lt_of_le ((isOpen_lt G.continuous.norm continuous_const).measure_pos μ
      (show {x : E | ‖G x‖ < 1}.Nonempty from ⟨0,by simp⟩))
      (measure_mono (fun x (hx : ‖G x‖ < 1) => hx.le : {x : E | ‖G x‖ < 1} ⊆ K))).ne'
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact nonzero (ContinuousLinearMap.ext fun x => h x)
  have outside : G x ≠ ι (P (G x)) := by
    rw [leftInv]
    change ι x + R • T x ≠ ι x
    simpa using smul_ne_zero hR hx
  have strict := strict_projection ι P fix contract outside
  rw [leftInv] at strict
  have den : 0 < ‖x‖ + ‖G x‖ := by linarith [norm_nonneg x]
  let t : ℝ := 2/(‖x‖+‖G x‖)
  have ht : 0 < t := div_pos (by norm_num) den
  let O := {y : E | ‖y‖ < 1} ∩ {y : E | 1 < ‖G y‖}
  have op : IsOpen O := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const G.continuous.norm)
  have point : t • x ∈ O := by
    change ‖t • x‖ < 1 ∧ 1 < ‖G (t • x)‖
    rw [map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t]
    constructor <;> field_simp [den] <;> linarith
  have diff : O ⊆ closedBall (0:E) 1 \ K := fun y hy =>
    ⟨by simpa [mem_closedBall] using hy.1.le,(show 1 < ‖G y‖ from hy.2).not_ge⟩
  have pd : 0 < μ.real (closedBall (0:E) 1 \ K) := ENNReal.toReal_pos
    ((op.measure_pos μ ⟨_,point⟩).trans_le (measure_mono diff)).ne'
    (measure_ne_top_of_subset sdiff_subset fin)
  rw [measureReal_sdiff sub clK.measurableSet fin] at pd
  exact ⟨posK,(one_lt_div posK).mpr (sub_pos.mp pd)⟩

end Busemann
