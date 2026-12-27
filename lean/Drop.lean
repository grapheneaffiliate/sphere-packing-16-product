import Remove

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

variable {p : I → I} {A : Finset I}

theorem drop_one (inv : Function.Involutive p) (A : Finset I) (f : I → ℝ)
    (h : ∀ i ∈ A, p i ∈ A → f i + f (p i) ≤ 0) :
    (∑ i ∈ A, f i) ≤ ∑ i ∈ leftover p A, f i := by
  have t : (∑ i ∈ paired p A, f i) = ∑ i ∈ paired p A, f (p i) :=
    sum_bij' (fun i _ => p i) (fun i _ => p i) (paired_closed p inv A)
      (paired_closed p inv A) (fun i _ => inv i) (fun i _ => inv i)
      (fun i _ => by rw [inv])
  have z : (∑ i ∈ paired p A, (f i+f (p i))) ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    exact h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  rw [sum_add_distrib,← t] at z
  have s := sum_union (f:=f) (split_disjoint p A)
  rw [split_a] at s
  linarith only [s,z]

def total (A : Finset I) (f : I → I → ℝ) : ℝ := ∑ x ∈ A, ∑ y ∈ A, f x y

theorem drop_both (inv : Function.Involutive p) (A : Finset I) (f : I → I → ℝ)
    (h1 : ∀ x ∈ A, ∀ y ∈ A, p x ∈ A → f x y + f (p x) y ≤ 0)
    (h2 : ∀ x ∈ A, ∀ y ∈ A, p y ∈ A → f x y + f x (p y) ≤ 0) :
    total A f ≤ total (leftover p A) f := by
  refine (drop_one inv A (fun x => ∑ y ∈ A, f x y) ?_).trans ?_
  · intro x hx hp
    rw [← sum_add_distrib]
    exact sum_nonpos fun y hy => h1 x hx y hy hp
  · exact sum_le_sum fun x hx => drop_one inv A (f x) (h2 x (mem_filter.mp hx).1)

theorem charge_leftover (inv : Function.Involutive p) (A : Finset I)
    (f : I → I → ℝ) (r : ℝ)
    (h1 : ∀ x ∈ A, ∀ y ∈ A, p x ∈ A → f x y + f (p x) y ≤ 0)
    (h2 : ∀ x ∈ A, ∀ y ∈ A, p y ∈ A → f x y + f x (p y) ≤ 0)
    (hi : ∀ x ∈ A, ∀ y ∈ A, f x y ≤ r) :
    total A f ≤ r*((leftover p A).card:ℝ)^2 := by
  refine (drop_both inv A f h1 h2).trans ?_
  calc
    _ ≤ ∑ _ ∈ leftover p A, ∑ _ ∈ leftover p A, r :=
      sum_le_sum fun x hx => sum_le_sum fun y hy =>
        hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    _ = _ := by simp only [sum_const,nsmul_eq_mul];ring

theorem total_le (A : Finset I) (k b : I → I → ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ A, k x y ≤ b x y) : total A k ≤ total A b :=
  sum_le_sum fun x hx => sum_le_sum (h x hx)

theorem total_const (A : Finset I) (q : ℝ) :
    total A (fun _ _ => q) = q * (A.card:ℝ)^2 := by
  simp only [total,sum_const,nsmul_eq_mul];ring

theorem total_indicator (A : Finset I) (p : I → I) (q : ℝ) :
    total A (fun x y => if p x=y then q else 0) = q * (paired p A).card := by
  unfold total
  have e : ∀ x, (∑ y ∈ A, if p x=y then q else (0:ℝ)) =
      (if p x ∈ A then q else 0) := by intro x;simp
  simp only [e,← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_comm];rfl

def bound (p : I → I) (a b c : ℝ) (x y : I) :=
  (if x=y then a else 0) + (if p x=y then b else 0) - c

theorem total_bound (A : Finset I) (p : I → I) (a b c : ℝ) :
    total A (bound p a b c) =
      a*(A.card:ℝ)+b*(paired p A).card-c*(A.card:ℝ)^2 := by
  have hd : total A (fun x y => if x=y then a else 0) = a*(A.card:ℝ) := by
    unfold total
    have s : ∀ x ∈ A, (∑ y ∈ A, if x=y then a else (0:ℝ)) = a := fun x hx => by simp [hx]
    rw [sum_congr rfl s,sum_const,nsmul_eq_mul,mul_comm]
  rw [← hd,← total_indicator A p b,← total_const A c]
  simp only [total,bound,sum_sub_distrib,sum_add_distrib]

#print axioms PhaseSix.drop_one
#print axioms PhaseSix.drop_both
#print axioms PhaseSix.charge_leftover
#print axioms PhaseSix.total_le
#print axioms PhaseSix.total_const
#print axioms PhaseSix.total_indicator
#print axioms PhaseSix.total_bound
