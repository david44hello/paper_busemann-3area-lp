/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Frames
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! # Global graph support on every coordinate slice for the actual power sums -/

@[expose] public section
noncomputable section
namespace Busemann
open Set Metric MeasureTheory Real Finset

def powerSum {k : ℕ} (p : ℝ) (x : Fin k → ℝ) := ∑ i, |x i|^p

private theorem powerSum_cont {k : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (powerSum (k := k) p) := by unfold powerSum; fun_prop (disch := positivity)

private theorem powerSum_scale {k : ℕ} (p : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin k → ℝ) :
    powerSum p (t • x) = t^p*powerSum p x := by
  simp [powerSum,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht,Real.mul_rpow ht.le (abs_nonneg _),mul_sum]

/-- In every finite ambient dimension, tilting any nonzero graph over a
coordinate k-plane strictly decreases its coordinate unit-ball volume.
The actual Lp case follows for every 1 ≤ p < ∞. The formula also holds for
the positive quasi-norm exponents. -/
theorem coordinate_Lp_graph_support {k m : ℕ} {p : ℝ} (hp : 0 < p)
    (T : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (nonzero : T≠0) :
    let K := {x : Fin k → ℝ | powerSum p x ≤ 1}
    let graph := {x : Fin k → ℝ | powerSum p x + powerSum p (T x) ≤ 1}
    0 < Measure.real volume graph ∧ 1 < Measure.real volume K / Measure.real volume graph := by
  let F := powerSum (k := k) p
  let G (x : Fin k → ℝ) := F x+powerSum p (T x)
  let K := {x | F x ≤ 1}
  let graph := {x | G x ≤ 1}
  have nn {d : ℕ} (x : Fin d → ℝ) : 0 ≤ powerSum p x := sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
  have fc : Continuous F := powerSum_cont hp
  have gc : Continuous G := fc.add ((powerSum_cont hp).comp T.continuous)
  have sub : graph ⊆ K := fun x hx => (le_add_of_nonneg_right (nn (T x))).trans hx
  have ball : K ⊆ closedBall (0:Fin k → ℝ) 1 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h := (single_le_sum (f := fun j => |x j|^p) (fun j _ => rpow_nonneg (abs_nonneg _) _) (mem_univ i)).trans (show F x ≤ 1 from hx)
    change |x i| ≤ 1
    by_contra! large
    exact h.not_gt (one_lt_rpow large hp)
  have fk : volume K ≠ ⊤ := measure_ne_top_of_subset ball ((isCompact_closedBall ..).measure_ne_top (μ := volume))
  have fg := measure_ne_top_of_subset sub fk
  have cg : IsClosed graph := isClosed_le gc continuous_const
  have z : G 0=0 := by simp [G,F,powerSum,zero_rpow hp.ne']
  have pg : 0 < volume.real graph := ENNReal.toReal_pos
    (((isOpen_lt gc continuous_const).measure_pos volume (show {x | G x < 1}.Nonempty from ⟨0,by change G 0 < 1; rw [z]; norm_num⟩)).trans_le
      (measure_mono (fun x (h : G x < 1) => h.le : {x | G x < 1} ⊆ graph))).ne' fg
  obtain ⟨x,i,hi⟩ : ∃ x i, T x i ≠ 0 := by
    by_contra! h; exact nonzero (ContinuousLinearMap.ext fun x => funext (h x))
  have gain : F x < G x := lt_add_of_pos_right _ ((rpow_pos_of_pos (abs_pos.mpr hi) p).trans_le
    (single_le_sum (f := fun j => |T x j|^p) (fun j _ => rpow_nonneg (abs_nonneg _) _) (mem_univ i)))
  have den : 0 < F x + G x := by linarith [nn x]
  let t := (2/(F x+G x))^(1/p)
  have tpos : 0 < t := rpow_pos_of_pos (div_pos (by norm_num) den) _
  have tp : t^p=2/(F x+G x) := by
    dsimp [t]; rw [←rpow_mul (div_pos (by norm_num) den).le,one_div_mul_cancel hp.ne',rpow_one]
  let O := {y | F y<1} ∩ {y | 1<G y}
  have op : IsOpen O := (isOpen_lt fc continuous_const).inter (isOpen_lt continuous_const gc)
  have gn : G (t • x)=t^p*G x := by simp [G,F,map_smul,powerSum_scale p tpos,mul_add]
  have pn : O.Nonempty := by
    refine ⟨t • x,?_,?_⟩
    · change powerSum p (t • x) < 1
      rw [powerSum_scale p tpos,tp]; change 2/(F x+G x)*F x<1
      field_simp [den]; linarith
    · change 1 < G (t • x)
      rw [gn,tp]; field_simp [den]; linarith
  have ds : O ⊆ K \ graph := fun y hy => ⟨(show F y<1 from hy.1).le,(show 1<G y from hy.2).not_ge⟩
  have pd : 0 < volume.real (K \ graph) := ENNReal.toReal_pos
    (((op.measure_pos volume pn).trans_le (measure_mono ds)).ne') (measure_ne_top_of_subset sdiff_subset fk)
  rw [measureReal_sdiff sub cg.measurableSet fk] at pd
  exact ⟨pg,(one_lt_div pg).mpr (sub_pos.mp pd)⟩

end Busemann
