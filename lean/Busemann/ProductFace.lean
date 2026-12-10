/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # Independence of the transverse gradient on the open face of a product -/

@[expose] public section
namespace Busemann
open Set Metric Filter Topology
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A convex function flat on S × {0} has a unique transverse derivative
along the relative interior of that face. Only transverse differentiability
at the two specified points is required. -/
theorem product_face_tilt_rigidity {H : E × Y → ℝ} (hH : ConvexOn ℝ univ H)
    {S : Set E} {c : ℝ} (flat : ∀ x ∈ S, H (x,0) = c)
    {a b : E} (ha : a ∈ S) (hb : b ∈ interior S)
    {A B : Y →L[ℝ] ℝ} (hA : HasFDerivAt (fun y => H (a,y)) A 0)
    (hB : HasFDerivAt (fun y => H (b,y)) B 0) : A = B := by
  have hc : ContinuousAt (fun t : ℝ => b+t • (b-a)) 0 := by fun_prop
  have hn : (fun t : ℝ => b+t • (b-a)) ⁻¹' S ∈ 𝓝 0 :=
    hc (by simpa using mem_interior_iff_mem_nhds.mp hb)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  let t := r/2
  have ht : 0 < t := half_pos hr
  let q := b+t • (b-a)
  have hq : q ∈ S := hball (by simpa [mem_ball,Real.dist_eq,abs_of_pos ht,abs_of_pos hr,t] using half_lt_self hr)
  let u := t/(1+t)
  let v := 1/(1+t)
  have den : 0 < 1+t := by linarith
  have h₁ : 0 < u := div_pos ht den
  have h₂ : 0 < v := div_pos zero_lt_one den
  have sum : u+v=1 := by dsimp [u,v]; field_simp; ring
  have scale : v*t=u := by dsimp [u,v]; ring
  have place : u • a + v • q = b := by
    dsimp [q]
    rw [smul_add,smul_smul,scale,smul_sub]
    calc
      _ = u • b+v • b := by abel
      _ = b := by rw [←add_smul,sum,one_smul]
  ext y
  let g (s : ℝ) := u*H (a,s • y)+v*c-H (b,(u*s) • y)
  have lower (s : ℝ) : 0 ≤ g s := by
    have h := hH.2 (show (a,s • y) ∈ univ by trivial) (show (q,(0:Y)) ∈ univ by trivial)
      h₁.le h₂.le sum
    change H (u • a+v • q,u • (s • y)+v • (0:Y)) ≤ _ at h
    simpa only [g,place,smul_zero,add_zero,smul_smul,flat q hq,smul_eq_mul,sub_nonneg] using h
  have g0 : g 0=0 := by dsimp [g]; simp [flat a ha,flat b (interior_subset hb)]; linear_combination c*sum
  have hl : IsLocalMin g 0 := Filter.Eventually.of_forall fun s => by rw [g0]; exact lower s
  have line : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const y
  have da := hA.comp_hasDerivAt_of_eq 0 line (by simp)
  have db := hB.comp_hasDerivAt_of_eq 0 line (by simp)
  have dg : HasDerivAt g (u*A y - B y*u) 0 := by
    apply ((da.const_mul u).add_const (v*c)).sub
    have inner : HasDerivAt (fun q : ℝ => u*q) u 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul u
    simpa [Function.comp_def] using db.comp_of_eq (0:ℝ) inner (by simp)
  have := hl.hasDerivAt_eq_zero dg
  exact (mul_left_cancel₀ h₁.ne' (show u*A y=u*B y by linarith))

end Busemann
