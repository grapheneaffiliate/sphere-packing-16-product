import FrameData
import ProductBase

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

abbrev Bits := Pos → Fin 2
abbrev Trits := Pos → Fin 3

def joinLetter (i : Fin 2) (j : Fin 3) : Letter :=
  ⟨(3*i.val+4*j.val)%6, by omega⟩

def modTwo (x : Letter) : Fin 2 := ⟨x.val%2,by omega⟩
def modThree (x : Letter) : Fin 3 := ⟨x.val%3,by omega⟩

theorem left_letter : ∀ i j, modTwo (joinLetter i j)=i := by decide +kernel
theorem right_letter : ∀ i j, modThree (joinLetter i j)=j := by decide +kernel
theorem back_letter : ∀ x, joinLetter (modTwo x) (modThree x)=x := by decide +kernel

def leftBits (x : Site) : Bits := fun i => modTwo (x i)
def rightTrits (x : Site) : Trits := fun i => modThree (x i)
def pairWord (u : Bits) (v : Trits) : Site := fun i => joinLetter (u i) (v i)

theorem left_word (u : Bits) (v : Trits) : leftBits (pairWord u v)=u :=
  funext fun _ => left_letter _ _
theorem right_word (u : Bits) (v : Trits) : rightTrits (pairWord u v)=v :=
  funext fun _ => right_letter _ _
theorem back_word (x : Site) : pairWord (leftBits x) (rightTrits x)=x :=
  funext fun _ => back_letter _

def joinPair : Bits × Trits ↪ Site :=
  ⟨fun p => pairWord p.1 p.2,by
    rintro ⟨u,v⟩ ⟨x,y⟩ e
    change pairWord u v=pairWord x y at e
    have h := congrArg leftBits e
    have k := congrArg rightTrits e
    simp only [left_word] at h
    simp only [right_word] at k
    exact Prod.ext h k⟩

def crossCode (U : Finset Bits) (V : Finset Trits) := (U ×ˢ V).map joinPair

theorem cross_card (U : Finset Bits) (V : Finset Trits) :
    (crossCode U V).card=U.card*V.card := by rw [crossCode,card_map,card_product]

theorem pair_mem {U : Finset Bits} {V : Finset Trits} {u : Bits} {v : Trits}
    (hu : u ∈ U) (hv : v ∈ V) : pairWord u v ∈ crossCode U V :=
  mem_map.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem cross_sub {U U' : Finset Bits} {V V' : Finset Trits}
    (a : U ⊆ U') (b : V ⊆ V') : crossCode U V ⊆ crossCode U' V' := by
  rintro x hx
  obtain ⟨⟨u,v⟩,e,rfl⟩ := mem_map.mp hx
  exact pair_mem (a (mem_product.mp e).1) (b (mem_product.mp e).2)

theorem cross_separated {U U' : Finset Bits} {V V' : Finset Trits}
    (h : Separates (crossCode U' V')) (a : U ⊆ U') (b : V ⊆ V') :
    Separates (crossCode U V) :=
  fun x hx y hy => h x (cross_sub a b hx) y (cross_sub a b hy)

def changed {D : Type*} [DecidableEq D] (x y : Pos → D) : Finset Pos :=
  univ.filter fun i => x i ≠ y i
def ham {D : Type*} [DecidableEq D] (x y : Pos → D) := (changed x y).card

theorem ham_eq_zero {D : Type*} [DecidableEq D] (x y : Pos → D) : ham x y=0 ↔ x=y := by
  constructor
  · intro h
    funext i
    by_contra e
    exact (notMem_empty i) ((card_eq_zero.mp h) ▸ (show i ∈ changed x y from
      mem_filter.mpr ⟨mem_univ i,e⟩))
  · rintro rfl
    simp [ham,changed]

def bitD (t : Form) := t.b+t.d
def triD (t : Form) := t.b+t.c

def flag (p : Bool) (j : Bin) : ℕ :=
  if p then (if j=1 ∨ j=3 then 1 else 0)
  else if j=1 ∨ j=2 then 1 else 0

theorem flags : ∀ i j k l, let x := wrap (joinLetter i k) (joinLetter j l)
    flag true x=(if i=j then 0 else 1) ∧ flag false x=(if k=l then 0 else 1) ∧
    (x.val=3 ↔ i≠j ∧ k=l) ∧ (x.val=1 ↔ i≠j ∧ k≠l) := by decide +kernel

theorem ham_sum {D : Type*} [DecidableEq D] (x y : Pos → D) :
    (∑ i, if x i=y i then (0:ℕ) else 1) = ham x y := by
  have e : (∑ i, if x i≠y i then (1:ℕ) else 0) = ham x y := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rfl
  rw [←e]
  refine sum_congr rfl fun i _ => ?_
  by_cases q : x i=y i <;> simp [q]

theorem ham_types (u x : Bits) (v y : Trits) :
    bitD (hist (pairWord u v) (pairWord x y))=ham u x ∧
    triD (hist (pairWord u v) (pairWord x y))=ham v y := by
  have q := histogram_sum (flag true) (pairWord u v) (pairWord x y)
  have r := histogram_sum (flag false) (pairWord u v) (pairWord x y)
  rw [Fin.sum_univ_four] at q r
  have h : ∀ i, flag true (wrap (pairWord u v i) (pairWord x y i)) =
      if u i=x i then 0 else 1 := fun i => (flags (u i) (x i) (v i) (y i)).1
  have k : ∀ i, flag false (wrap (pairWord u v i) (pairWord x y i)) =
      if v i=y i then 0 else 1 := fun i => (flags (u i) (x i) (v i) (y i)).2.1
  simp only [h,ham_sum] at q
  simp only [k,ham_sum] at r
  constructor
  · rw [q]
    simp [bitD,hist,flag]
  · rw [r]
    simp [triD,hist,flag]

#print axioms PhaseSix.left_letter
#print axioms PhaseSix.right_letter
#print axioms PhaseSix.back_letter
#print axioms PhaseSix.left_word
#print axioms PhaseSix.right_word
#print axioms PhaseSix.back_word
#print axioms PhaseSix.cross_card
#print axioms PhaseSix.pair_mem
#print axioms PhaseSix.cross_sub
#print axioms PhaseSix.cross_separated
#print axioms PhaseSix.ham_eq_zero
#print axioms PhaseSix.flags
#print axioms PhaseSix.ham_sum
#print axioms PhaseSix.ham_types
