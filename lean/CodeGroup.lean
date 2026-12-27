import LiftGroup

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem side_minus_two (u v : F2) (i : Pos) : (2:ℤ) ∣
    sideTwo u i - sideTwo v i - sideTwo (u-v) i := by
  simp only [sideTwo,←sum_sub_distrib,Pi.sub_apply]
  apply dvd_sum
  intro k _
  rw [← sub_mul,← sub_mul]
  apply dvd_mul_of_dvd_left
  exact (show ∀ a b : Fin 2, (2:ℤ) ∣ (a.val:ℤ)-b.val-(a-b).val by decide +kernel) _ _

theorem side_minus_three (u v : F3) (i : Pos) : (3:ℤ) ∣
    sideThree u i - sideThree v i - sideThree (u-v) i := by
  simp only [sideThree,←sum_sub_distrib,Pi.sub_apply]
  apply dvd_sum
  intro k _
  rw [← sub_mul,← sub_mul]
  apply dvd_mul_of_dvd_left
  exact (show ∀ a b : Fin 3, (3:ℤ) ∣ (a.val:ℤ)-b.val-(a-b).val by decide +kernel) _ _

theorem raw_minus (z t : Param) (i : Pos) : (6:ℤ) ∣
    rawWord z i-rawWord t i-rawWord (z-t) i := by
  have a := side_minus_two z.1 t.1 i
  have b := side_minus_three z.2 t.2 i
  simp only [rawWord,Prod.fst_sub,Prod.snd_sub]
  omega

theorem word_minus (z t : Param) : word (z-t)=word z-word t := by
  funext i
  rw [Pi.sub_apply]
  apply Fin.ext
  have h := carry_letter (word z i) (word t i)
  have q := raw_minus z t i
  have r := word_congr z i
  have s := word_congr t i
  have g := word_congr (z-t) i
  omega

theorem code_zero : (0:Site) ∈ code := by
  let a : Param := 0
  exact mem_image.mpr ⟨a-a,mem_univ _,by rw [word_minus,sub_self]⟩

def optimalSubgroup : AddSubgroup Site :=
  closedGroup (code : Set Site) code_zero (by
    intro x hx y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp (show x ∈ code from hx)
    obtain ⟨t,_,rfl⟩ := mem_image.mp (show y ∈ code from hy)
    exact (show word z-word t ∈ code from mem_image.mpr ⟨z-t,mem_univ _,word_minus _ _⟩))

theorem explicit_words : wordsOf optimalSubgroup=code := by
  ext x
  rw [words_mem]
  rfl

def attainingLattice : AddSubgroup V := liftGroup optimalSubgroup

theorem explicit_set : (attainingLattice : Set V)=gridPacking code := by
  rw [attainingLattice,lift_group_eq,explicit_words]

theorem lattice_witness : bracket attainingLattice ∧ spaced (attainingLattice : Set V) ∧
    density (attainingLattice : Set V)=optimum := by
  refine ⟨lift_bracket _,?_⟩
  rw [explicit_set]
  exact ⟨grid_spacing code code_admitted,physical_attained⟩

#print axioms PhaseSix.side_minus_two
#print axioms PhaseSix.side_minus_three
#print axioms PhaseSix.raw_minus
#print axioms PhaseSix.word_minus
#print axioms PhaseSix.code_zero
#print axioms PhaseSix.explicit_words
#print axioms PhaseSix.explicit_set
#print axioms PhaseSix.lattice_witness
