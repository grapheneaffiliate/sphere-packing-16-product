import WordCRT

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

variable {U : Finset Bits} {C : Finset Trits}
variable {u x : Bits} {v y : Trits}

def typeOfPair (u x : Bits) (v y : Trits) : Form :=
  hist (pairWord u v) (pairWord x y)

theorem min_pair (h : Separates (crossCode U C)) (hu : u ∈ U) (hx : x ∈ U)
    (hv : v ∈ C) (hy : y ∈ C) (he : u≠x ∨ v≠y) : 24 ≤ distOf (typeOfPair u x v y) := by
  unfold typeOfPair
  rw [oriented]
  apply h _ (pair_mem hu hv) _ (pair_mem hx hy)
  intro e
  rcases he with q|q
  · apply q; simpa only [left_word] using congrArg leftBits e
  · apply q; simpa only [right_word] using congrArg rightTrits e

theorem min_bits (h : Separates (crossCode U C)) (hu : u ∈ U) (hx : x ∈ U)
    (hv : v ∈ C) (ne : u≠x) : 3 ≤ ham u x := by
  have m := min_pair h hu hx hv hv (.inl ne)
  obtain ⟨a,b⟩ := ham_types u x v v
  rw [(ham_eq_zero _ _).mpr rfl] at b
  unfold typeOfPair distOf at m
  unfold bitD at a
  unfold triD at b
  omega

theorem min_trits (h : Separates (crossCode U C)) (hu : u ∈ U)
    (hv : v ∈ C) (hy : y ∈ C) (ne : v≠y) : 6 ≤ ham v y := by
  have m := min_pair h hu hu hv hy (.inr ne)
  obtain ⟨a,b⟩ := ham_types u u v y
  rw [(ham_eq_zero _ _).mpr rfl] at a
  unfold typeOfPair distOf at m
  unfold bitD at a
  unfold triD at b
  omega

def outside (v y : Trits) := (changed v y)ᶜ
def retain (v y : Trits) (u : Bits) : ↥(outside v y) → Fin 2 := fun i => u i.val

theorem outside_size (v y : Trits) : (outside v y).card=16-ham v y := by
  rw [outside,card_compl,Fintype.card_fin]
  rfl

theorem no_three (h : retain v y u = retain v y x) : (typeOfPair u x v y).d=0 := by
  change shape (pairWord u v) (pairWord x y) 3=0
  rw [shape,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have e := (mem_filter.mp hi).2
  have r := (flags (u i) (x i) (v i) (y i)).2.2.1.mp (congrArg Fin.val e)
  have t : i ∈ outside v y := by simp [outside,changed,r.2]
  exact r.1 (congrFun h ⟨i,t⟩)

theorem projection (h : Separates (crossCode U C))
    (hv : v ∈ C) (hy : y ∈ C) (m : ham v y ≤ 8) :
    U.card ≤ 2^(16-ham v y) := by
  have inj : Set.InjOn (retain v y) (U : Set Bits) := by
    intro u hu x hx e
    by_contra ne
    have p := no_three e
    have q := min_bits h hu hx hv ne
    have r := min_pair h hu hx hv hy (.inl ne)
    obtain ⟨a,b⟩ := ham_types u x v y
    unfold bitD at a
    unfold triD at b
    unfold distOf typeOfPair at r
    unfold typeOfPair at p
    omega
  have z := card_le_card_of_injOn (retain v y) (t:=univ) (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,outside_size] at z
  exact z

def permittedProduct (a : ℕ) (r : Form) : Prop :=
  (bitD r=0 ∨ 3≤bitD r) ∧ (triD r=0 ∨ 6≤triD r) ∧
  (triD r=0 ∨ 8<triD r ∨ a ≤ 2^(16-triD r)) ∧
  ((bitD r=0 ∧ triD r=0) ∨ 24≤distOf r)

instance (a : ℕ) (r : Form) : Decidable (permittedProduct a r) := by
  unfold permittedProduct
  infer_instance

theorem product_column (h : Separates (crossCode U C)) (hu : u ∈ U) (hx : x ∈ U)
    (hv : v ∈ C) (hy : y ∈ C) : permittedProduct U.card (typeOfPair u x v y) := by
  obtain ⟨a,b⟩ := ham_types u x v y
  rw [permittedProduct,typeOfPair,a,b]
  refine ⟨?_,?_,?_,?_⟩
  · exact (eq_or_ne u x).imp (ham_eq_zero _ _).mpr (min_bits h hu hx hv)
  · exact (eq_or_ne v y).imp (ham_eq_zero _ _).mpr (min_trits h hu hv hy)
  · exact .inr ((lt_or_ge 8 (ham v y)).imp_right (projection h hv hy))
  · by_cases e : u=x
    · by_cases t : v=y
      · exact .inl ⟨(ham_eq_zero _ _).mpr e,(ham_eq_zero _ _).mpr t⟩
      · exact .inr (min_pair h hu hx hv hy (.inr t))
    · exact .inr (min_pair h hu hx hv hy (.inl e))

#print axioms PhaseSix.min_pair
#print axioms PhaseSix.min_bits
#print axioms PhaseSix.min_trits
#print axioms PhaseSix.outside_size
#print axioms PhaseSix.no_three
#print axioms PhaseSix.projection
#print axioms PhaseSix.product_column
