/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.Walsh
public import Busemann.ChoiData
import Mathlib.Tactic

/-! # The finite-difference ridge form on all orthants of a cross-polytope -/

@[expose] public section
noncomputable section
namespace Busemann
open Finset
variable {k : ℕ}

private theorem char_split (S : Subsets k) (j : Fin k) (σ : Orthants k) :
    character S σ = (∏ i ∈ univ.erase j, signFactor S i (σ i))*signFactor S j (σ j) :=
  (prod_erase_mul _ _ (mem_univ j)).symm

theorem character_flip (S : Subsets k) (j : Fin k) (σ : Orthants k) :
    character S (flip σ j) = (if j ∈ S then -1 else 1)*character S σ := by
  rw [char_split S j (flip σ j),char_split S j σ]
  have e : (∏ i ∈ univ.erase j, signFactor S i (flip σ j i)) =
      ∏ i ∈ univ.erase j, signFactor S i (σ i) := prod_congr rfl fun i hi => by
        simp [flip,Function.update_of_ne (ne_of_mem_erase hi)]
  rw [e]
  by_cases hj : j ∈ S <;> cases h : σ j <;> simp [flip,signFactor,hj,h]

theorem character_toggle (S : Subsets k) (j : Fin k) (σ : Orthants k) :
    character (toggle j S) σ = bitSign (σ j)*character S σ := by
  rw [char_split _ j _,char_split S j σ]
  have e : (∏ i ∈ univ.erase j, signFactor (toggle j S) i (σ i)) =
      ∏ i ∈ univ.erase j, signFactor S i (σ i) := by
    apply prod_congr rfl; intro i hi
    by_cases hj : j ∈ S <;> simp [signFactor,toggle,hj,ne_of_mem_erase hi]
  rw [e]
  by_cases hj : j ∈ S <;> cases h : σ j <;> simp [bitSign,signFactor,toggle,hj,h]

private theorem sign_synthesis (g : Subsets k → ℝ) (j : Fin k) (σ : Orthants k) :
    bitSign (σ j)*synthesis g σ = synthesis (fun T => g (toggle j T)) σ := by
  let e : Subsets k ≃ Subsets k := ⟨toggle j,toggle j,toggle_toggle j,toggle_toggle j⟩
  unfold synthesis
  rw [← e.sum_comp (fun T => character T σ*g (toggle j T))]
  simp only [e,Equiv.coe_fn_mk,toggle_toggle,character_toggle,mul_assoc,mul_sum]

private theorem diff_synthesis (g : Subsets k → ℝ) (j : Fin k) :
    ridgeDiff (synthesis g) j = synthesis (fun T => if j∈T then g T else 0) := by
  funext σ
  simp only [ridgeDiff,synthesis,character_flip,←sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl; intro T _
  by_cases h : j ∈ T <;> simp [h] <;> ring

private theorem avg_synthesis (g : Subsets k → ℝ) : squareAverage (synthesis g) = ∑ T, (g T)^2 := by
  rw [squareAverage,walsh_parseval]; field_simp

private theorem avg_sum (s : Finset (Fin k)) (g : Fin k → Subsets k → ℝ) :
    squareAverage (fun σ => ∑ i ∈ s, synthesis (g i) σ) = ∑ T, (∑ i ∈ s, g i T)^2 := by
  have e : (fun σ => ∑ i ∈ s, synthesis (g i) σ) = synthesis (fun T => ∑ i ∈ s, g i T) := by
    funext σ; simp only [synthesis,mul_sum]; rw [sum_comm]
  rw [e,avg_synthesis]

theorem ridge_diagonalization (g : Subsets k → Fin k → ℝ) :
    ridgeEnergy (fun i σ => bitSign (σ i)*synthesis (fun S => g S i) σ) = orthantEnergy g := by
  let x (i : Fin k) (T : Subsets k) := g (toggle i T) i
  simp only [ridgeEnergy,sign_synthesis,diff_synthesis,avg_sum,avg_synthesis,orthantEnergy]
  change (∑ j, ((∑ T, (∑ i ∈ univ.erase j, if j∈T then x i T else 0)^2) +
      ∑ i ∈ univ.erase j, ∑ T, (if j∈T then x i T else 0)^2)) -
    ((∑ T, (∑ i, x i T)^2) + ∑ i, ∑ T, (x i T)^2) = _
  have swap (j : Fin k) : (∑ i ∈ univ.erase j, ∑ T, (if j∈T then x i T else 0)^2) =
      ∑ T, ∑ i ∈ univ.erase j, (if j∈T then x i T else 0)^2 := sum_comm
  simp_rw [swap,←sum_add_distrib]
  rw [sum_comm, sum_comm (f := fun i T => (x i T)^2),←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl; intro T _
  let S := ∑ i, x i T
  let N := ∑ i, (x i T)^2
  have term (j : Fin k) :
      (∑ i ∈ univ.erase j, if j∈T then x i T else 0)^2 +
      (∑ i ∈ univ.erase j, (if j∈T then x i T else 0)^2) =
      if j∈T then S^2+N-2*S*x j T else 0 := by
    by_cases h : j∈T
    · simp only [if_pos h]
      have e₁ : ∑ i ∈ univ.erase j, x i T = S-x j T := sub_eq_of_eq_add
        (sum_erase_add _ _ (mem_univ j)).symm |>.symm
      have e₂ : ∑ i ∈ univ.erase j, (x i T)^2 = N-(x j T)^2 := by
        apply eq_sub_of_add_eq; exact sum_erase_add _ _ (mem_univ j)
      rw [e₁,e₂]; ring
    · simp [h]
  simp_rw [term]
  simp [sum_ite_mem,sum_sub_distrib,←mul_sum,blockEnergy,x,S,N,nsmul_eq_mul] <;> ring

theorem cross_polytope_ridge_floor (g : Subsets k → Fin k → ℝ)
    (gauge : ∀ S, (¬ Odd S.card ∨ S.card < 3) → ∀ i, g S i = 0) :
    (∑ σ : Orthants k, ∑ i, (synthesis (fun S => g S i) σ)^2) / (2:ℝ)^k ≤
      ridgeEnergy (fun i σ => bitSign (σ i)*synthesis (fun S => g S i) σ) := by
  rw [ridge_diagonalization,(cross_polytope_walsh_floor g gauge).1]
  exact (cross_polytope_walsh_floor g gauge).2

end Busemann
