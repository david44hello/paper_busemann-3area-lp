/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.SphereMean
import Mathlib.Tactic

/-! # The gauge-fixed chiral tilt on the round slice

The tilt and scalar harmonic below are scaled by five. Their common scaling
cancels in the normalized Hessian. -/

@[expose] public section
noncomputable section
namespace Busemann.Spherical
open Finset Real

theorem tilt_derivative (x h : V3) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => tilt (fun l => x l+t*h l) i) (tiltDifferential x h i) 0 := by
  let f (k : Fin 3) (t : ℝ) := x k + t*h k
  have c (k) : HasDerivAt (f k) (h k) 0 := by
    simpa [f] using ((hasDerivAt_id (0:ℝ)).mul_const (h k)).const_add (x k)
  have hs := (((c 0).pow 4).add ((c 1).pow 4)).add ((c 2).pow 4)
  have hleft := (((c i).pow 3).const_mul 20).sub (((hs.const_mul 15).add_const 3).mul (c i))
  have hright := ((c i).const_mul 5).mul (((c (i+1)).pow 2).sub ((c (i+2)).pow 2))
  convert hleft.add hright using 1
  · funext t; rfl
  · simp [tiltDifferential,Pi.add_apply,Pi.pow_apply,Fin.sum_univ_three,f,fourth]; ring

theorem density_gram (X : M3) (x : V3) :
    scaledHessianDensity X x = ∑ i, ∑ j, ∑ a, ∑ b,
      (X i j*X a b)*(x j*x b*localGram x i a) := by
  simp only [scaledHessianDensity,localGram,radialTilt,Fin.sum_univ_three]
  ring

theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → V3 → ℝ) (hc : ∀ i ∈ s, Continuous (f i)) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean,longitude,sample]
  | insert i s h ih =>
    simp only [sum_insert h]
    rw [mean_add (hc i (mem_insert_self ..)) (continuous_finsetSum _ (fun j hj =>
      hc j (mem_insert_of_mem hj))),ih (fun j hj => hc j (mem_insert_of_mem hj))]

theorem gram_integral (X : M3) :
    mean (scaledHessianDensity X) = ∑ i, ∑ j, ∑ a, ∑ b,
      (X i j*X a b)*mean (fun x => x j*x b*localGram x i a) := by
  have h (i a : Fin 3) : Continuous (fun x => localGram x i a) := by
    unfold localGram radialTilt partialTilt tiltDifferential tilt fourth
    fun_prop
  rw [show scaledHessianDensity X = _ from funext (density_gram X)]
  rw [mean_sum]
  · apply sum_congr rfl; intro i _
    rw [mean_sum]
    · apply sum_congr rfl; intro j _
      rw [mean_sum]
      · apply sum_congr rfl; intro a _
        rw [mean_sum]
        · apply sum_congr rfl; intro b _; rw [mean_mul]
        · intro b _; fun_prop
      · intro a _; fun_prop
    · intro j _; fun_prop
  · intro i _; fun_prop

end Busemann.Spherical
