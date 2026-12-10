/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Calibration
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Exact certificates for the two rational three-cone forms of Paper A -/

@[expose] public section
noncomputable section
namespace Busemann
open Set
theorem sphere_choi_certificate (u v : V3) :
    let X := outer u v
    sphereForm X - 65/4 * frobeniusSq X =
      (3457/572) * choiPlus v u + (49/3)/(19/13) * skewSquares (19/13) X +
      (11780/429-65/4-(49/3)/(19/13)) * forwardSq X +
      (19840/429-3188/143-(49/3)*(19/13)) * reverseSq X := by
  unfold sphereForm chiral choiPlus frobeniusSq skewSquares
  simp [forwardSq,reverseSq,diagonalSq,diagonalCross,offCross,outer] <;> ring

theorem sphere_rankOne : (65/4:ℝ) ∈ rankOneFloors sphereForm := by
  intro u v
  apply sub_nonneg.mp
  rw [sphere_choi_certificate]
  have h₁ : 0 ≤ forwardSq (outer u v) := by unfold forwardSq; positivity
  have h₂ : 0 ≤ reverseSq (outer u v) := by unfold reverseSq; positivity
  have h₃ : 0 ≤ skewSquares (19/13) (outer u v) := by unfold skewSquares; positivity
  linarith only [choiPlus_nonneg v u,h₁,h₂,h₃]

theorem tetrakis_choi_certificate (u v : V3) :
    tetrakisForm (outer u v) - (4825/96)*frobeniusSq (outer u v) =
      (4657/96)*choiPlus u v + (3505/96)*choiPlus v u + (2507/48)*skewSquares 1 (outer u v) := by
  simp [tetrakisForm,chiral,choiPlus,frobeniusSq,skewSquares,diagonalSq,forwardSq,reverseSq,
    diagonalCross,offCross,outer] <;> ring

theorem tetrakis_rankOne : IsGreatest (rankOneFloors tetrakisForm) (4825/96) := by
  constructor
  · intro u v
    apply sub_nonneg.mp
    rw [tetrakis_choi_certificate]
    have hs : 0 ≤ skewSquares 1 (outer u v) := by unfold skewSquares; positivity
    linarith only [choiPlus_nonneg u v,choiPlus_nonneg v u,hs]
  · intro μ hμ
    have h := hμ (fun _ => 1) (fun _ => 1)
    norm_num [tetrakisForm,chiral,outer,frobeniusSq,diagonalSq,diagonalCross,forwardSq,reverseSq,offCross] at h
    linarith

private theorem isolate {d c a b lo hi : ℝ} (h : lo ≤ hi) (hd : hi ≤ d)
    (ha : hi < a) (hc : d+4*c ≤ lo) (hl : (d+4*c-lo)^2 ≤ 4*(a-lo)*(b-lo))
    (hu : 4*(a-hi)*(b-hi) ≤ (d+4*c-hi)^2) :
    ∃ μ ∈ Icc lo hi, IsGreatest (calibratedFloors (chiral d c a b)) μ := by
  let f := fun t : ℝ => (d+4*c-t)^2-4*(a-t)*(b-t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨μ,hm,eq⟩ := intermediate_value_Icc h hf.continuousOn
    (show (0:ℝ) ∈ Icc (f lo) (f hi) from ⟨sub_nonpos.mpr hl,sub_nonneg.mpr hu⟩)
  exact ⟨μ,hm,exact_chiral_floor (hm.2.trans hd) (hm.2.trans_lt ha) (hc.trans hm.1) (sub_eq_zero.mp eq)⟩

/-- Each raw form is negative on the identity and has a positive optimal calibrated
floor strictly below a floor valid on every real rank-one matrix. -/
theorem rational_three_cone_separation :
    sphereForm axis / frobeniusSq axis = -1/12 ∧
    (∃ μ ∈ Icc (15.6211:ℝ) 15.6213, IsGreatest (calibratedFloors sphereForm) μ) ∧
    (65/4:ℝ) ∈ rankOneFloors sphereForm ∧
    tetrakisForm axis / frobeniusSq axis = -63/32 ∧
    (∃ μ ∈ Icc (50.1337:ℝ) 50.1339, IsGreatest (calibratedFloors tetrakisForm) μ) ∧
    IsGreatest (rankOneFloors tetrakisForm) (4825/96) := by
  refine ⟨?_,?_,sphere_rankOne,?_,?_,tetrakis_rankOne⟩
  · norm_num [sphereForm,chiral,axis,frobeniusSq,diagonalSq,forwardSq,reverseSq,offCross,diagonalCross]
  · apply isolate <;> norm_num
  · norm_num [tetrakisForm,chiral,axis,frobeniusSq,diagonalSq,forwardSq,reverseSq,offCross,diagonalCross]
  · apply isolate <;> norm_num

end Busemann
