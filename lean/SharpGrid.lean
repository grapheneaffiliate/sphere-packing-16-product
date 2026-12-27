import EncodeSix
import WeightSix
import ProductBase

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem positive_distance (x y : Site) (h : x ≠ y) : 0 < distance x y := by
  by_contra! q
  apply h
  funext i
  have z : (wrap (x i) (y i)).val^2 ≤ distance x y :=
    single_le_sum (f:=fun j => (wrap (x j) (y j)).val^2)
      (fun j _ => Nat.zero_le _) (mem_univ i)
  apply (same _ _).mp
  apply Fin.ext
  change _ = 0
  by_contra u
  have z' : 0 < (wrap (x i) (y i)).val^2 := pow_pos (Nat.pos_of_ne_zero u) _
  omega

theorem code_shells (x : Site) (hx : x ∈ code) (y : Site) (hy : y ∈ code) (h : x ≠ y) :
    12 ∣ distance x y ∧ 24 ≤ distance x y := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  have g := positive_distance _ _ h
  have e := valid_square (lifted_ok z t)
  rw [distance_sq] at e
  omega

theorem code_admitted : Short 46 code := by
  intro x hx y hy h
  have a := code_shells x hx y hy h
  omega

#print axioms PhaseSix.positive_distance
#print axioms PhaseSix.code_shells
#print axioms PhaseSix.code_admitted
