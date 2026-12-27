import WordCRT
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Coset.Card

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem plus_letter : ∀ x y : Letter,
    modTwo (x+y)=modTwo x+modTwo y ∧ modThree (x+y)=modThree x+modThree y := by decide +kernel
theorem combination : ∀ x y : Letter,
    joinLetter (modTwo x) (modThree y)=(3:ℕ) • x+(4:ℕ) • y := by decide +kernel

def takeTwo : Site →+ Bits where
  toFun := leftBits
  map_zero' := by funext i;exact (show modTwo 0=0 by decide +kernel)
  map_add' x y := funext fun i => (plus_letter (x i) (y i)).1

def takeThree : Site →+ Trits where
  toFun := rightTrits
  map_zero' := by funext i;exact (show modThree 0=0 by decide +kernel)
  map_add' x y := funext fun i => (plus_letter (x i) (y i)).2

def wordsOf {D : Type*} [Fintype D] [AddGroup D] (H : AddSubgroup D) :=
  univ.filter fun x => x ∈ H

theorem words_mem {D : Type*} [Fintype D] [AddGroup D] {H : AddSubgroup D} {x : D} :
    x ∈ wordsOf H ↔ x ∈ H := by simp [wordsOf]

theorem words_card {D : Type*} [Fintype D] [AddGroup D] (H : AddSubgroup D) :
    (wordsOf H).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun x => x ∈ H)).symm

theorem words_power {n : ℕ} [NeZero n] (hp : n.Prime) (H : AddSubgroup (Pos → Fin n)) :
    ∃ k ≤ 16, (wordsOf H).card=n^k := by
  rw [words_card,←Nat.dvd_prime_pow hp]
  have e := H.card_addSubgroup_dvd_card
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin] at e
  exact e

theorem independent_projections (H : AddSubgroup Site) (x y : Site)
    (a : x ∈ H) (b : y ∈ H) :
    pairWord (leftBits x) (rightTrits y) ∈ H := by
  have e : pairWord (leftBits x) (rightTrits y)=(3:ℕ) • x+(4:ℕ) • y := by
    funext i
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    exact combination _ _
  rw [e]
  exact H.add_mem (H.nsmul_mem a 3) (H.nsmul_mem b 4)

theorem cartesian (H : AddSubgroup Site) :
    wordsOf H = crossCode (wordsOf (H.map takeTwo)) (wordsOf (H.map takeThree)) := by
  ext z
  constructor
  · intro h
    have hz := words_mem.mp h
    have l : leftBits z ∈ wordsOf (H.map takeTwo) :=
      words_mem.mpr (AddSubgroup.mem_map.mpr ⟨z,hz,rfl⟩)
    have r : rightTrits z ∈ wordsOf (H.map takeThree) :=
      words_mem.mpr (AddSubgroup.mem_map.mpr ⟨z,hz,rfl⟩)
    simpa only [back_word] using pair_mem l r
  · intro h
    obtain ⟨⟨u,v⟩,e,rfl⟩ := mem_map.mp h
    obtain ⟨i,j⟩ := mem_product.mp e
    change u ∈ wordsOf (H.map takeTwo) at i
    change v ∈ wordsOf (H.map takeThree) at j
    obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp (words_mem.mp i)
    obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp (words_mem.mp j)
    exact words_mem.mpr (independent_projections H x y hx hy)

def HasProduct (A : Finset Site) :=
  ∃ (U : Finset Bits) (C : Finset Trits) (a b : ℕ),
    A=crossCode U C ∧ U.card=2^a ∧ C.card=3^b

theorem subgroup_product (H : AddSubgroup Site) : HasProduct (wordsOf H) := by
  obtain ⟨a,_,e⟩ := words_power (by decide) (H.map takeTwo)
  obtain ⟨b,_,f⟩ := words_power (by decide) (H.map takeThree)
  exact ⟨_,_,a,b,cartesian H,e,f⟩

#print axioms PhaseSix.plus_letter
#print axioms PhaseSix.combination
#print axioms PhaseSix.words_mem
#print axioms PhaseSix.words_card
#print axioms PhaseSix.words_power
#print axioms PhaseSix.independent_projections
#print axioms PhaseSix.cartesian
#print axioms PhaseSix.subgroup_product
