import VectorSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

abbrev F2 := Fin 4 → Fin 2
abbrev F3 := Fin 8 → Fin 3
abbrev Param := F2 × F3

def sideTwo (x : F2) (i : Pos) : ℤ := ∑ k, ((x k).val:ℤ)*binGen k i
def sideThree (x : F3) (i : Pos) : ℤ := ∑ k, ((x k).val:ℤ)*terGen k i

def rawWord (z : Param) (i : Pos) : ℤ := 3*sideTwo z.1 i+4*sideThree z.2 i

def word (z : Param) : Site :=
  fun i => ⟨(rawWord z i % 6).toNat,by omega⟩

def code : Finset Site := univ.image word

theorem word_congr (z : Param) (i : Pos) :
    6 ∣ ((word z i).val:ℤ) - rawWord z i := by
  simp only [word]
  omega

theorem left_read (z : Param) (k : Fin 4) :
    ((word z (binPivot k)).val : ℤ)%2=(z.1 k).val := by
  have h := word_congr z (binPivot k)
  have l : sideTwo z.1 (binPivot k)=(z.1 k).val := by
    simp only [sideTwo,binSys,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true]
  rw [rawWord,l] at h
  omega

theorem right_read (z : Param) (k : Fin 8) :
    ((word z (terPivot k)).val : ℤ)%3=(z.2 k).val := by
  have h := word_congr z (terPivot k)
  have r : sideThree z.2 (terPivot k)=(z.2 k).val := by
    simp only [sideThree,terSys,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true]
  rw [rawWord,r] at h
  omega

theorem distinct_words : Function.Injective word := by
  intro z t h
  apply Prod.ext
  · funext i
    apply Fin.ext
    have l := left_read z i
    rw [h,left_read] at l
    omega
  · funext j
    apply Fin.ext
    have r := right_read z j
    rw [h,right_read] at r
    omega

theorem code_card : code.card=104976 := by
  rw [code,card_image_of_injective _ distinct_words,card_univ,Fintype.card_prod]
  simp [F2,F3]

theorem code_check (z : Param) : Checks (spin (rawWord z)) := by
  have a := spin_sum two_check (fun i => ((z.1 i).val:ℤ))
  have b := spin_sum three_check (fun i => ((z.2 i).val:ℤ))
  convert spin_add a b using 2
  funext j
  simp only [rawWord,sideTwo,sideThree,mul_sum]
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  · exact sum_congr rfl fun k _ => by ring

def representative (a b : Letter) : ℤ := ((a.val:ℤ)+3-(b.val:ℤ))%6-3
def lifted (x y : Site) : Vec := fun i => representative (x i) (y i)

theorem representative_ok : ∀ a b : Letter,
    (6 ∣ representative a b-((a.val:ℤ)-b.val)) ∧
    (representative a b)^2 = ((wrap a b).val:ℤ)^2 := by decide +kernel

theorem distance_sq (x y : Site) : normSq (lifted x y)=(distance x y:ℤ) := by
  simp only [normSq,lifted,distance,Nat.cast_sum,Nat.cast_pow]
  exact sum_congr rfl fun i _ => (representative_ok _ _).2

theorem lifted_ok (z t : Param) : Checks (spin (lifted (word z) (word t))) := by
  refine spin_mod (spin_sub (code_check z) (code_check t)) ?_
  intro i
  have m := (representative_ok (word z i) (word t i)).1
  have u := word_congr z i
  have v := word_congr t i
  simp only [lifted]
  omega

#print axioms PhaseSix.word_congr
#print axioms PhaseSix.left_read
#print axioms PhaseSix.right_read
#print axioms PhaseSix.distinct_words
#print axioms PhaseSix.code_card
#print axioms PhaseSix.code_check
#print axioms PhaseSix.representative_ok
#print axioms PhaseSix.distance_sq
#print axioms PhaseSix.lifted_ok
