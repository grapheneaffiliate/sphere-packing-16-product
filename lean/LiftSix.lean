import PeriodSix
import SharpGrid

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def expanded (n : Vec) (x y : Site) : ℤ :=
  ∑ i, (6*n i+(x i).val-(y i).val)^2

theorem expanded_eq (n : Vec) (x y : Site) :
    (expanded n x y:ℝ)=6*‖period n+(offset x-offset y)‖^2 := by
  rw [physical_scale]
  unfold expanded
  push_cast
  rfl

theorem pointwise_wrap (a b : Letter) (k : ℤ) :
    ((wrap a b).val:ℤ)^2 ≤ (6*k+a.val-b.val)^2 ∧
      12 ∣ (6*k+a.val-b.val)^2 - ((wrap a b).val:ℤ)^2 := by
  have hr : -3≤representative a b ∧ representative a b ≤ 2 := by
    unfold representative
    omega
  obtain ⟨u,hv⟩ := (representative_ok a b).1
  have e : 6*k+(a.val:ℤ)-b.val=representative a b+6*(k-u) := by omega
  rw [e,←(representative_ok a b).2]
  constructor
  · rcases lt_trichotomy k u with h|h|h
    · have t : representative a b+6*(k-u)≤ -4 := by omega
      nlinarith
    · rw [h,sub_self,mul_zero,add_zero]
    · have t : 3≤representative a b+6*(k-u) := by omega
      nlinarith
  · exact ⟨(k-u)*(representative a b+3*(k-u)),by ring⟩

theorem expanded_min (n : Vec) (x y : Site) :
    (distance x y:ℤ) ≤ expanded n x y ∧ 12 ∣ expanded n x y-(distance x y:ℤ) := by
  simp only [distance,expanded,Nat.cast_sum,Nat.cast_pow]
  refine ⟨sum_le_sum fun i _ => (pointwise_wrap _ _ _).1,?_⟩
  rw [←sum_sub_distrib]
  exact dvd_sum fun i _ => (pointwise_wrap _ _ _).2

theorem expanded_self (n : Vec) (hn : period n ≠ 0) (x : Site) :
    36 ≤ expanded n x x ∧ 36 ∣ expanded n x x := by
  have eq : expanded n x x=36*normSq n := by
    simp only [expanded,add_sub_cancel_right,normSq,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hp : ∃ i, n i ≠ 0 := by
    by_contra! t
    apply hn
    simp [period,t]
  obtain ⟨i,hi⟩ := hp
  have hu := single_le_sum (f:=fun j => n j^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have ht : 0 < normSq n := lt_of_lt_of_le (sq_pos_of_ne_zero hi) hu
  rw [eq]
  omega

def AllowedSquare (a : ℝ) := a=24 ∨ a=36 ∨ 46<a

theorem all_lifts {A : Finset Site} (h : Short 46 A) {x y : Site}
    (hx : x ∈ A) (hy : y ∈ A) (n : Vec) (ne : x≠y ∨ period n≠0) :
    AllowedSquare (6*‖period n+(offset x-offset y)‖^2) := by
  have e : expanded n x y=24 ∨ expanded n x y=36 ∨ 46<expanded n x y := by
    by_cases t : x=y
    · subst y
      have l := expanded_self n (ne.resolve_left (not_not.mpr rfl)) x
      omega
    have z := expanded_min n x y
    have p := h x hx y hy t
    omega
  rw [←expanded_eq,AllowedSquare]
  exact_mod_cast e

theorem achieved (x y : Site) :
    ∃ n : Vec, 6*‖period n+(offset x-offset y)‖^2=distance x y := by
  choose n hn using fun i => (representative_ok (x i) (y i)).1
  refine ⟨n,?_⟩
  have e : expanded n x y = distance x y := by
    rw [← distance_sq]
    refine sum_congr rfl fun i _ => ?_
    rw [show 6*n i+(x i).val-(y i).val=lifted x y i by
      unfold lifted;linarith only [hn i]]
  rw [← expanded_eq,e,Int.cast_natCast]

#print axioms PhaseSix.expanded_eq
#print axioms PhaseSix.pointwise_wrap
#print axioms PhaseSix.expanded_min
#print axioms PhaseSix.expanded_self
#print axioms PhaseSix.all_lifts
#print axioms PhaseSix.achieved
