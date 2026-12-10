/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Busemann.SpherePolynomial
import Mathlib.Tactic

/-! # Exact Beta moment matrices in the symmetric Choi parity block -/

@[expose] public section
noncomputable section
namespace Busemann.Spherical.Block
open Busemann.Spherical Matrix
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

def basisFn (x : V3) : V3 := ![2*x 2*x 0^2*x 1^2, -x 2*(1-x 2^2)*(1-2*x 2^2),
    -(x 2)^3*(1-2*x 2^2)]

def detWeight (x : V3) := 1-4*(x 0^2*x 1^2+x 1^2*x 2^2+x 2^2*x 0^2)+16*x 0^2*x 1^2*x 2^2

def P : M3 := !![12,-20,-2;-20,72,38;-2,38,215]
def D : M3 := !![620,-1140,-50;-1140,5672,3542;-50,3542,32175]

private def base00 : List Term :=
  [⟨4,4,2,4⟩]

private def base01 : List Term :=
  [⟨2,2,2,-2⟩, ⟨2,2,4,6⟩, ⟨2,2,6,-4⟩]

private def base02 : List Term :=
  [⟨2,2,4,-2⟩, ⟨2,2,6,4⟩]

private def base11 : List Term :=
  [⟨0,0,2,1⟩, ⟨0,0,4,-6⟩, ⟨0,0,6,13⟩, ⟨0,0,8,-12⟩,
   ⟨0,0,10,4⟩]

private def base12 : List Term :=
  [⟨0,0,4,1⟩, ⟨0,0,6,-5⟩, ⟨0,0,8,8⟩, ⟨0,0,10,-4⟩]

private def base22 : List Term :=
  [⟨0,0,6,1⟩, ⟨0,0,8,-4⟩, ⟨0,0,10,4⟩]

private def baseTable : Matrix (Fin 3) (Fin 3) (List Term) := !![base00,base01,base02;base01,base11,base12;base02,base12,base22]

theorem ordinary_moments (i j : Fin 3) :
    mean (fun x => 1 * basisFn x i * basisFn x j) = P i j / 3465 := by
  have pol (x : V3) : 1 * basisFn x i * basisFn x j = series 0 0 0 (baseTable i j) x := by
    fin_cases i <;> fin_cases j <;> norm_num [basisFn,detWeight,baseTable,base00,base01,base02,base11,base12,base22,series,mono] <;> ring
  let N : Matrix (Fin 3) (Fin 3) ℚ := !![12,-20,-2;-20,72,38;-2,38,215]
  have tab : ∀ r s : Fin 3, momentSum 0 0 0 (baseTable r s) = N r s / 3465 := by decide +kernel
  simp_rw [pol,mean_series,tab]
  fin_cases i <;> fin_cases j <;> norm_num [N,P]

private def mass00 : List Term :=
  [⟨4,4,2,4⟩, ⟨4,6,4,-16⟩, ⟨6,4,4,-16⟩, ⟨6,6,2,-16⟩,
   ⟨6,6,4,64⟩]

private def mass01 : List Term :=
  [⟨2,2,2,-2⟩, ⟨2,2,4,6⟩, ⟨2,2,6,-4⟩, ⟨2,4,4,8⟩,
   ⟨2,4,6,-24⟩, ⟨2,4,8,16⟩, ⟨4,2,4,8⟩, ⟨4,2,6,-24⟩,
   ⟨4,2,8,16⟩, ⟨4,4,2,8⟩, ⟨4,4,4,-56⟩, ⟨4,4,6,112⟩,
   ⟨4,4,8,-64⟩]

private def mass02 : List Term :=
  [⟨2,2,4,-2⟩, ⟨2,2,6,4⟩, ⟨2,4,6,8⟩, ⟨2,4,8,-16⟩,
   ⟨4,2,6,8⟩, ⟨4,2,8,-16⟩, ⟨4,4,4,8⟩, ⟨4,4,6,-48⟩,
   ⟨4,4,8,64⟩]

private def mass11 : List Term :=
  [⟨0,0,2,1⟩, ⟨0,0,4,-6⟩, ⟨0,0,6,13⟩, ⟨0,0,8,-12⟩,
   ⟨0,0,10,4⟩, ⟨0,2,4,-4⟩, ⟨0,2,6,24⟩, ⟨0,2,8,-52⟩,
   ⟨0,2,10,48⟩, ⟨0,2,12,-16⟩, ⟨2,0,4,-4⟩, ⟨2,0,6,24⟩,
   ⟨2,0,8,-52⟩, ⟨2,0,10,48⟩, ⟨2,0,12,-16⟩, ⟨2,2,2,-4⟩,
   ⟨2,2,4,40⟩, ⟨2,2,6,-148⟩, ⟨2,2,8,256⟩, ⟨2,2,10,-208⟩,
   ⟨2,2,12,64⟩]

private def mass12 : List Term :=
  [⟨0,0,4,1⟩, ⟨0,0,6,-5⟩, ⟨0,0,8,8⟩, ⟨0,0,10,-4⟩,
   ⟨0,2,6,-4⟩, ⟨0,2,8,20⟩, ⟨0,2,10,-32⟩, ⟨0,2,12,16⟩,
   ⟨2,0,6,-4⟩, ⟨2,0,8,20⟩, ⟨2,0,10,-32⟩, ⟨2,0,12,16⟩,
   ⟨2,2,4,-4⟩, ⟨2,2,6,36⟩, ⟨2,2,8,-112⟩, ⟨2,2,10,144⟩,
   ⟨2,2,12,-64⟩]

private def mass22 : List Term :=
  [⟨0,0,6,1⟩, ⟨0,0,8,-4⟩, ⟨0,0,10,4⟩, ⟨0,2,8,-4⟩,
   ⟨0,2,10,16⟩, ⟨0,2,12,-16⟩, ⟨2,0,8,-4⟩, ⟨2,0,10,16⟩,
   ⟨2,0,12,-16⟩, ⟨2,2,6,-4⟩, ⟨2,2,8,32⟩, ⟨2,2,10,-80⟩,
   ⟨2,2,12,64⟩]

private def massTable : Matrix (Fin 3) (Fin 3) (List Term) := !![mass00,mass01,mass02;mass01,mass11,mass12;mass02,mass12,mass22]

theorem weighted_moments (i j : Fin 3) :
    mean (fun x => detWeight x * basisFn x i * basisFn x j) = D i j / (221*3465) := by
  have pol (x : V3) : detWeight x * basisFn x i * basisFn x j = series 0 0 0 (massTable i j) x := by
    fin_cases i <;> fin_cases j <;> norm_num [basisFn,detWeight,massTable,mass00,mass01,mass02,mass11,mass12,mass22,series,mono] <;> ring
  let N : Matrix (Fin 3) (Fin 3) ℚ := !![620,-1140,-50;-1140,5672,3542;-50,3542,32175]
  have tab : ∀ r s : Fin 3, momentSum 0 0 0 (massTable r s) = N r s / (221*3465) := by decide +kernel
  simp_rw [pol,mean_series,tab]
  fin_cases i <;> fin_cases j <;> norm_num [N,D]

end Busemann.Spherical.Block
