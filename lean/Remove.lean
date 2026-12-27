import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp


set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def leftover (p : I → I) (A : Finset I) := A.filter (fun x => p x ∉ A)
def paired (p : I → I) (A : Finset I) := A.filter (fun x => p x ∈ A)

theorem split_a (p : I → I) (A : Finset I) : paired p A ∪ leftover p A = A :=
  filter_union_filter_not_eq _ _

theorem split_disjoint (p : I → I) (A : Finset I) :
    Disjoint (paired p A) (leftover p A) :=
  disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2

theorem split_size (p : I → I) (A : Finset I) :
    (A.card : ℝ) - (paired p A).card = (leftover p A).card := by
  have t := card_union_of_disjoint (split_disjoint p A)
  rw [split_a] at t
  exact sub_eq_of_eq_add' (by exact_mod_cast t)

theorem paired_closed (p : I → I) (inv : Function.Involutive p) (A : Finset I)
    (x : I) (h : x ∈ paired p A) : p x ∈ paired p A := by
  have t := mem_filter.mp h
  exact mem_filter.mpr ⟨t.2,by rw [inv];exact t.1⟩

theorem cancel (p : I → I) (inv : Function.Involutive p) (A : Finset I)
    (f : I → ℝ) (hf : ∀ x, f (p x) = -f x) :
    (∑ x ∈ A, f x) = ∑ x ∈ leftover p A, f x := by
  have e : (∑ x ∈ paired p A, f x) = ∑ x ∈ paired p A, -f x := by
    symm
    refine sum_bij' (fun i _ => p i) (fun i _ => p i) (paired_closed p inv A)
      (paired_closed p inv A) (fun i _ => inv i) (fun i _ => inv i) ?_
    exact fun i _ => (hf i).symm
  rw [sum_neg_distrib] at e
  have z : (∑ x ∈ paired p A, f x) = 0 := by linarith
  have s := sum_union (f:=f) (split_disjoint p A)
  rw [split_a,z,zero_add] at s
  exact s

theorem reduce_two (p : I → I) (inv : Function.Involutive p) (A : Finset I)
    (f : I → I → ℝ) (h1 : ∀ x y, f (p x) y = -f x y) (h2 : ∀ x y, f x (p y) = -f x y) :
    (∑ x ∈ A, ∑ y ∈ A, f x y) =
      ∑ x ∈ leftover p A, ∑ y ∈ leftover p A, f x y := by
  rw [cancel p inv A (fun x => ∑ y ∈ A, f x y)
    (fun x => by simp only [h1,sum_neg_distrib])]
  exact sum_congr rfl fun x _ => cancel p inv A (f x) (h2 x)

theorem signed_bound (p : I → I) (inv : Function.Involutive p) (A : Finset I)
    (f : I → I → ℝ) (h1 : ∀ x y, f (p x) y = -f x y) (h2 : ∀ x y, f x (p y) = -f x y)
    (h : ∀ x y, f x y ≤ 1) :
    (∑ x ∈ A, ∑ y ∈ A, f x y) ≤ ((A.card:ℝ) - (paired p A).card)^2 := by
  rw [reduce_two p inv A f h1 h2,split_size]
  calc
    _ ≤ ∑ _ ∈ leftover p A, ∑ _ ∈ leftover p A, (1:ℝ) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
    _ = _ := by simp [sq]

#print axioms PhaseSix.split_a
#print axioms PhaseSix.split_disjoint
#print axioms PhaseSix.split_size
#print axioms PhaseSix.paired_closed
#print axioms PhaseSix.cancel
#print axioms PhaseSix.reduce_two
#print axioms PhaseSix.signed_bound
