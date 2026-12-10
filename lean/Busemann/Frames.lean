/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.ProjectionSupport
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-! # A determinant calibration on all frames over a complemented slice -/

@[expose] public section
noncomputable section
namespace Busemann
open MeasureTheory Metric Set
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]

def frameBall (L : E →L[ℝ] X) : Set E := {x | ‖L x‖ ≤ 1}

def frameDensity (μ : Measure E) (L : E →L[ℝ] X) :=
  μ.real (closedBall (0:E) 1) / μ.real (frameBall L)

/-- Global strict support on every injective frame whose image leaves the
base subspace. Singular projected frames are included. The determinant is
taken in the coordinate space E, and the density uses its ordinary Haar volume. -/
theorem strict_frame_calibration (μ : Measure E) [μ.IsAddHaarMeasure]
    (ι : E →ₗᵢ[ℝ] X) (P : X →L[ℝ] E) (fix : ∀ x, P (ι x) = x) (contract : ∀ z, ‖P z‖ ≤ ‖z‖)
    (L : E →L[ℝ] X) (inj : Function.Injective L) (different : ∃ x, L x ≠ ι (P (L x))) :
    |LinearMap.det (P.comp L).toLinearMap| < frameDensity μ L := by
  let A := P.comp L
  let K := frameBall L
  let B := closedBall (0:E) 1
  obtain ⟨C,_,hC⟩ := L.toLinearMap.injective_iff_antilipschitz.mp inj
  have bound (x : E) : ‖x‖ ≤ (C:ℝ)*‖L x‖ := by simpa using hC.le_mul_dist x 0
  have compK : IsCompact K := by
    apply (isCompact_closedBall (0:E) (C:ℝ)).of_isClosed_subset (isClosed_le L.continuous.norm continuous_const)
    intro x hx
    exact mem_closedBall.mpr (by simpa using (bound x).trans (show (C:ℝ)*‖L x‖ ≤ C by
      simpa using mul_le_mul_of_nonneg_left (show ‖L x‖ ≤ 1 from hx) C.coe_nonneg))
  have pos (F : E →L[ℝ] X) : 0 < μ (frameBall F) :=
    ((isOpen_lt F.continuous.norm continuous_const).measure_pos μ
      (show {x : E | ‖F x‖ < 1}.Nonempty from ⟨0,by simp⟩)).trans_le
      (measure_mono (fun _ (h : _ < (1:ℝ)) => h.le : {x : E | ‖F x‖ < 1} ⊆ frameBall F))
  have Kpos : 0 < μ.real K := ENNReal.toReal_pos (pos L).ne' (compK.measure_ne_top (μ := μ))
  have fin := (isCompact_closedBall (0:E) 1).measure_ne_top (μ := μ)
  change |LinearMap.det A.toLinearMap| < μ.real B / μ.real K
  apply (lt_div_iff₀ Kpos).mpr
  by_cases zero : LinearMap.det A.toLinearMap=0
  · rw [zero,abs_zero,zero_mul]
    exact ENNReal.toReal_pos ((isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono ball_subset_closedBall)).ne' fin
  let I := A '' K
  have hI : IsClosed I := (compK.image A.continuous).isClosed
  have hsub : I ⊆ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall.mpr (by simpa [A] using (contract (L x)).trans (show ‖L x‖ ≤ 1 from hx))
  have meas : μ.real I = |LinearMap.det A.toLinearMap| * μ.real K := by
    change (μ (A.toLinearMap '' K)).toReal = _
    rw [μ.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [←meas]
  obtain ⟨x,hx⟩ := different
  have lt : ‖A x‖ < ‖L x‖ := strict_projection ι P fix contract hx
  let t := 2/(‖A x‖+‖L x‖)
  have den : 0 < ‖A x‖+‖L x‖ := by linarith [norm_nonneg (A x)]
  have ht : 0 < t := div_pos (by norm_num) den
  have scaled : ‖A (t • x)‖ < 1 ∧ 1 < ‖L (t • x)‖ := by
    rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t]; constructor <;> field_simp [den] <;> linarith
  have hne : ((ball (0:E) 1) \ I).Nonempty := by
    refine ⟨_,by simpa [mem_ball] using scaled.1,?_⟩
    rintro ⟨w,hw,he⟩
    have injA : Function.Injective A.toLinearMap := LinearMap.ker_eq_bot.mp (by
      by_contra hn; exact zero (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
    have eq : w=t • x := injA (show A w = A (t • x) by simpa only [map_smul] using he)
    exact scaled.2.not_ge (eq ▸ hw : t • x ∈ K)
  have dp : 0 < μ.real (B \ I) := ENNReal.toReal_pos
    (((isOpen_ball.sdiff hI).measure_pos μ hne).trans_le
      (measure_mono (sdiff_subset_sdiff_left ball_subset_closedBall))).ne'
    (measure_ne_top_of_subset sdiff_subset fin)
  rwa [measureReal_sdiff hsub hI.measurableSet fin,sub_pos] at dp

end Busemann
