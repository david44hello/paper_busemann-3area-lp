/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.SphereMean
import Mathlib.Tactic

/-! # Evaluating finite polynomial surface integrals in rational arithmetic -/

@[expose] public section
noncomputable section
namespace Busemann.Spherical
open Finset

def latRat : ℕ → ℕ → ℚ
  | 0,n => 1/(n+1)
  | m+1,n => latRat m n - latRat m (n+2)

def lonRat (a b : ℕ) : ℚ := match b with
  | 0 => ∏ i ∈ range a, (2*(i:ℚ)+1)/(2*i+2)
  | b+1 => lonRat a b - lonRat (a+1) b

def moment (a b c : ℕ) : ℚ :=
  if a%2=0 ∧ b%2=0 ∧ c%2=0 then latRat (a/2+b/2) c * lonRat (a/2) (b/2) else 0

private theorem lat_cast (a b : ℕ) : (latRat a b : ℝ) = latData a b := by
  induction a generalizing b with
  | zero => simp [latRat,latData]
  | succ a ih => simp [latRat,latData,ih]

private theorem lon_cast (a b : ℕ) : (lonRat a b : ℝ) = lonData a b := by
  induction b generalizing a with
  | zero => simp [lonRat,lonData]
  | succ b ih => simp [lonRat,lonData,ih]

theorem mean_mono (a b c : ℕ) : mean (mono a b c) = (moment a b c : ℝ) := by
  unfold moment
  split_ifs with h
  · obtain ⟨ha,hb,hc⟩ := h
    have eq := mean_even_mono (a/2) (b/2) (c/2)
    rw [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega,show 2*(c/2)=c by omega] at eq
    simpa only [Rat.cast_mul,lat_cast,lon_cast] using eq
  · rw [mean_odd_mono (by simp only [Nat.odd_iff]; omega : Odd a ∨ Odd b ∨ Odd c)]
    simp

structure Term where
  a : ℕ
  b : ℕ
  c : ℕ
  coeff : ℤ

def series (a b c : ℕ) : List Term → V3 → ℝ
  | [],_ => 0
  | q::qs,x => q.coeff * mono (a+q.a) (b+q.b) (c+q.c) x + series a b c qs x

def momentSum (a b c : ℕ) : List Term → ℚ
  | [] => 0
  | q::qs => q.coeff * moment (a+q.a) (b+q.b) (c+q.c) + momentSum a b c qs

theorem mean_series (a b c : ℕ) (L : List Term) :
    mean (series a b c L) = (momentSum a b c L : ℝ) := by
  have cont (l : List Term) : Continuous (series a b c l) := by
    induction l with
    | nil => exact continuous_const
    | cons q l ih =>
      change Continuous (fun x => (q.coeff:ℝ)*mono _ _ _ x + series a b c l x)
      unfold mono; fun_prop
  induction L with
  | nil => simp [series,momentSum,mean,longitude,sample]
  | cons q L ih =>
    change mean (fun x => (q.coeff:ℝ)* mono _ _ _ x + series a b c L x) = _
    rw [mean_add (by unfold mono; fun_prop) (cont L),mean_mul,mean_mono,ih]
    simp [momentSum]

def incidence (j i : Fin 3) : ℕ := if i=j then 1 else 0

theorem weighted_series (j b : Fin 3) (L : List Term) (x : V3) :
    x j*x b*series 0 0 0 L x = series (incidence j 0+incidence b 0)
      (incidence j 1+incidence b 1) (incidence j 2+incidence b 2) L x := by
  induction L with
  | nil => simp [series]
  | cons q L ih =>
    simp only [series,mul_add,ih,Nat.zero_add]
    congr 1
    fin_cases j <;> fin_cases b <;> norm_num [incidence,mono,pow_add] <;> ring

end Busemann.Spherical
