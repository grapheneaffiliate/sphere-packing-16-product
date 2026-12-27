import Balance

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

abbrev Letter := Fin 6
abbrev Bin := Fin 4
abbrev Site := Fin 16 → Letter
abbrev Shape := Bin → ℕ

def translate (a : Letter) : Letter := ⟨(a.val+3)%6, Nat.mod_lt _ (by decide)⟩
def invert (b : Bin) : Bin := ⟨3-b.val,by omega⟩

def wrap (a b : Letter) : Bin :=
  let d := (a.val+6-b.val)%6
  ⟨min d (6-d),by omega⟩

def opposite (x : Site) : Site := fun i => translate (x i)
def reverse (w : Shape) : Shape := fun j => w (invert j)

def shape (x y : Site) : Shape :=
  fun j => (univ.filter (fun i => wrap (x i) (y i) = j)).card

theorem twice_letter : ∀ a, translate (translate a) = a := by decide +kernel

theorem twice_bin : ∀ b, invert (invert b) = b := by decide +kernel

theorem moved_left : ∀ a b j, wrap (translate a) b = j ↔ wrap a b = invert j := by
  decide +kernel

theorem moved_right : ∀ a b j, wrap a (translate b) = j ↔ wrap a b = invert j := by
  decide +kernel

theorem double_turn : Function.Involutive opposite := fun x => funext fun i => twice_letter (x i)

theorem reverse_twice : Function.Involutive reverse := by
  intro w
  funext i
  simp only [reverse,twice_bin]

theorem torus_flip : Flip opposite shape reverse := by
  refine ⟨double_turn,reverse_twice,?_,?_⟩
  · intro x y
    funext j
    simp only [shape,opposite,moved_left,reverse]
  · intro x y
    funext j
    simp only [shape,opposite,moved_right,reverse]

def allThree : Shape := fun j => if j=3 then 16 else 0

theorem max_bin : ∀ a b, wrap a b = 3 ↔ b = translate a := by decide +kernel

theorem at_opposite (x y : Site) : shape x y=allThree ↔ y=opposite x := by
  constructor
  · intro h
    have e := congrFun h 3
    simp only [shape,allThree,↓reduceIte] at e
    have t : univ.filter (fun i => wrap (x i) (y i)=3) = univ := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [e,card_univ,Fintype.card_fin]
    funext i
    apply (max_bin _ _).mp
    have hv : i ∈ univ.filter (fun r => wrap (x r) (y r)=3) := by rw [t];simp
    exact (mem_filter.mp hv).2
  · rintro rfl
    funext j
    have e : ∀ i, wrap (x i) (opposite x i) = 3 := fun i => (max_bin _ _).2 rfl
    simp only [shape,allThree,e]
    by_cases h : j=3
    · subst j;simp
    · simp [h,Ne.symm h]

theorem opposite_mass (A : Finset Site) : mass A shape allThree = (paired opposite A).card := by
  unfold mass tag
  simp only [at_opposite]
  simp [paired]
  congr 1
  ext x
  simp

#print axioms PhaseSix.twice_letter
#print axioms PhaseSix.twice_bin
#print axioms PhaseSix.moved_left
#print axioms PhaseSix.moved_right
#print axioms PhaseSix.double_turn
#print axioms PhaseSix.reverse_twice
#print axioms PhaseSix.torus_flip
#print axioms PhaseSix.max_bin
#print axioms PhaseSix.at_opposite
#print axioms PhaseSix.opposite_mass
