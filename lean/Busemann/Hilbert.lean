/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Frames
import Mathlib.Tactic

/-! # Global Hilbert-space specialization of the Busemann support theorem -/

@[expose] public section
noncomputable section
namespace Busemann
open MeasureTheory

/-- For a Hilbert slice, take the actual orthogonal projection. There is
no condition on the rank of its restriction to the competing frame. -/
theorem hilbert_global_support {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : Submodule ℝ X) [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (L : K →L[ℝ] X)
    (inj : Function.Injective L) (different : ∃ x, L x ∉ K) :
    |LinearMap.det (K.orthogonalProjectionOnto.comp L).toLinearMap| < frameDensity μ L := by
  obtain ⟨x,hx⟩ := different
  apply strict_frame_calibration μ K.subtypeₗᵢ K.orthogonalProjectionOnto
    K.orthogonalProjectionOnto_mem_subspace_eq_self K.norm_orthogonalProjectionOnto_apply_le L inj
  exact ⟨x,fun h => hx (h ▸ (K.orthogonalProjectionOnto (L x)).property)⟩

end Busemann
