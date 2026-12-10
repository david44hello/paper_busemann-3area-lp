/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Orthant Walsh energies in the cross-polytope second variation -/

@[expose] public section
noncomputable section
namespace Busemann
open Finset
variable {k : ℕ}
abbrev Subsets (k : ℕ) := Finset (Fin k)
abbrev Orthants (k : ℕ) := Fin k → Bool

def signFactor (S : Subsets k) (i : Fin k) (b : Bool) : ℝ :=
  if i ∈ S ∧ b = true then -1 else 1

def character (S : Subsets k) (σ : Orthants k) : ℝ := ∏ i, signFactor S i (σ i)

theorem character_orthogonality (S T : Subsets k) :
    ∑ σ, character S σ * character T σ = if S = T then (2:ℝ)^k else 0 := by
  simp_rw [character,← prod_mul_distrib]
  have e := sum_prod_piFinset (ι := Fin k) (univ : Finset Bool)
    (fun i b => signFactor S i b * signFactor T i b)
  rw [show (∑ σ : Orthants k, ∏ i, signFactor S i (σ i)*signFactor T i (σ i)) =
    ∏ i, ∑ b : Bool, signFactor S i b * signFactor T i b by simpa only [Fintype.piFinset_univ] using e]
  by_cases h : S = T
  · subst T
    simp only [if_pos rfl]
    calc
      _ = ∏ _i : Fin k, (2:ℝ) := prod_congr rfl fun i _ => by
        by_cases hi : i ∈ S <;> norm_num [Fintype.sum_bool,signFactor,hi]
      _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! same
      exact h (Finset.ext same)
    apply prod_eq_zero (mem_univ i)
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp_all [Fintype.sum_bool,signFactor]

def synthesis (g : Subsets k → ℝ) (σ : Orthants k) := ∑ S, character S σ * g S

theorem walsh_parseval (g : Subsets k → ℝ) :
    ∑ σ, (synthesis g σ)^2 = (2:ℝ)^k * ∑ S, (g S)^2 := by
  calc
    _ = ∑ σ, ∑ S, ∑ T, character S σ * character T σ * (g S*g T) := by
      apply sum_congr rfl
      intro σ _
      simp only [synthesis,pow_two,sum_mul,mul_sum]
      apply sum_congr rfl; intro S _
      apply sum_congr rfl; intro T _
      ring
    _ = ∑ S, ∑ T, (∑ σ, character S σ * character T σ) * (g S*g T) := by
      rw [sum_comm]
      apply sum_congr rfl; intro S _
      rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
      simp_rw [character_orthogonality]
      simp [ite_mul, mul_sum,pow_two]

/-- Multiplication by coordinate sign i permutes the Walsh labels. -/
def toggle (i : Fin k) (S : Subsets k) := if i ∈ S then S.erase i else insert i S

theorem toggle_toggle (i : Fin k) (S : Subsets k) : toggle i (toggle i S) = S := by
  by_cases h : i ∈ S <;> simp [toggle,h]

def blockEnergy (T : Subsets k) (x : Fin k → ℝ) : ℝ :=
  ((T.card:ℝ)-1) * ((∑ i, x i)^2 + ∑ i, (x i)^2) - 2*(∑ i, x i)*∑ i ∈ T, x i

theorem high_walsh_block (T : Subsets k) (ht : 4 ≤ T.card) (x : Fin k → ℝ) :
    (5/3:ℝ)*(∑ i, (x i)^2) ≤ blockEnergy T x := by
  let t : ℝ := T.card
  let s := ∑ i, x i
  let q := ∑ i ∈ T, x i
  let n := ∑ i, (x i)^2
  have h4 : (4:ℝ) ≤ t := by dsimp [t]; exact_mod_cast ht
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have cs : q^2 ≤ t*n := by
    have h₁ := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) x
    have h₂ : ∑ i ∈ T, (x i)^2 ≤ n := sum_le_univ_sum_of_nonneg fun i => sq_nonneg (x i)
    exact (by simpa [q,t] using h₁ : q^2 ≤ t*∑ i ∈ T, (x i)^2).trans
      (mul_le_mul_of_nonneg_left h₂ (by linarith))
  change 5/3*n ≤ (t-1)*(s^2+n)-2*s*q
  apply le_of_mul_le_mul_left (a := t-1) _ (by linarith)
  nlinarith only [sq_nonneg ((t-1)*s-q),cs,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h4) (by linarith : 0 ≤ t-2/3)) hn]

/-- The finite Walsh expression for minus the normalized second volume variation.
The coefficients are the components of the contracted facet tilt. -/
def orthantEnergy (g : Subsets k → Fin k → ℝ) :=
  ∑ T, blockEnergy T (fun i => g (toggle i T) i)

theorem cross_polytope_walsh_floor (g : Subsets k → Fin k → ℝ)
    (gauge : ∀ S, (¬ Odd S.card ∨ S.card < 3) → ∀ i, g S i = 0) :
    (∑ σ : Orthants k, ∑ i, (synthesis (fun S => g S i) σ)^2) / (2:ℝ)^k =
        ∑ S, ∑ i, (g S i)^2 ∧
      (∑ S, ∑ i, (g S i)^2) ≤ orthantEnergy g := by
  constructor
  · rw [sum_comm]
    simp_rw [walsh_parseval]
    rw [← mul_sum,sum_comm (f := fun i S => (g S i)^2)]
    field_simp
  · have reindex (i : Fin k) : ∑ S, (g S i)^2 = ∑ S, (g (toggle i S) i)^2 := by
      let e : Subsets k ≃ Subsets k := ⟨toggle i,toggle i,toggle_toggle i,toggle_toggle i⟩
      exact (e.sum_comp (fun S => (g S i)^2)).symm
    rw [sum_comm]; simp_rw [reindex]; rw [sum_comm]
    apply sum_le_sum
    intro T _
    let x (i : Fin k) := g (toggle i T) i
    change (∑ i, (x i)^2) ≤ blockEnergy T x
    by_cases hi : 4 ≤ T.card
    · have h := high_walsh_block T hi x
      have : 0 ≤ ∑ i, (x i)^2 := by positivity
      linarith
    by_cases two : T.card = 2
    · have zero : ∑ i ∈ T, x i = 0 := sum_eq_zero fun i him => by
        dsimp [x,toggle]; rw [if_pos him]
        apply gauge; right; rw [card_erase_of_mem him,two]; decide
      simp only [blockEnergy,two,zero]; push_cast
      nlinarith only [sq_nonneg (∑ i, x i)]
    · have zero (i) : x i = 0 := by
        apply gauge
        by_cases him : i ∈ T
        · right; simp [toggle,him,card_erase_of_mem]; omega
        · rcases (show T.card=0 ∨ T.card=1 ∨ T.card=3 by omega) with h|h|h <;>
            norm_num [toggle,him,card_insert_of_notMem,h]
      simp [blockEnergy,zero]

end Busemann
