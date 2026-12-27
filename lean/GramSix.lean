import SixGrid
import Drop

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def Gram (k : I → I → ℤ) : Prop :=
  ∀ (A : Finset I) (u : I → ℤ), 0 ≤ ∑ x ∈ A, ∑ y ∈ A, u x * u y * k x y

theorem gram_const (k : ℤ) (h : 0 ≤ k) : Gram (I:=I) (fun _ _ => k) := by
  intro A u
  simp only [← sum_mul,← sum_mul_sum]
  exact mul_nonneg (mul_self_nonneg _) h

theorem gram_plus {p q : I → I → ℤ} (hp : Gram p) (hq : Gram q) :
    Gram (fun x y => p x y + q x y) := by
  intro A u
  simp only [mul_add,sum_add_distrib]
  exact add_nonneg (hp A u) (hq A u)

theorem gram_factor {p : I → I → ℤ} (hp : Gram p)
    (f g : I → ℤ) (h : I → I → ℤ)
    (e : ∀ x y, 2 * h x y = f x*f y + 3*(g x*g y)) :
    Gram (fun x y => h x y * p x y) := by
  intro A u
  have m := hp A (fun x => u x*f x)
  have n := hp A (fun x => u x*g x)
  have d : 2*(∑ x ∈ A, ∑ y ∈ A, u x * u y * (h x y*p x y)) =
      (∑ x ∈ A, ∑ y ∈ A, u x*f x * (u y*f y)*p x y) +
      3*(∑ x ∈ A, ∑ y ∈ A, u x*g x * (u y*g y)*p x y) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show 2*(u x*u y*(h x y*p x y)) =
      u x*u y*(2*h x y)*p x y by ring, e]
    ring
  dsimp only
  omega

theorem gram_sign {p : I → I → ℤ} (hp : Gram p) (f : I → ℤ)
    (h : I → I → ℤ) (e : ∀ x y, h x y = f x*f y) :
    Gram (fun x y => h x y * p x y) := by
  intro A u
  apply le_of_le_of_eq (hp A (fun x => u x*f x))
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  dsimp only
  rw [e]
  ring

def hexA (x : ℕ) : ℤ :=
  match x%6 with | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | _ => 1
def hexB (x : ℕ) : ℤ :=
  match x%6 with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | _ => -1
def parity (x : ℕ) : ℤ := if x%2=0 then 1 else -1

def oneHex (j : Bin) : ℤ := hexA j.val
def twoHex (j : Bin) : ℤ := hexA (2*j.val)
def lastHex (j : Bin) : ℤ := parity j.val

theorem oneGram : ∀ x y : Letter, 2*oneHex (wrap x y) =
    hexA x.val * hexA y.val + 3*(hexB x.val * hexB y.val) := by decide +kernel

theorem twoGram : ∀ x y : Letter, 2*twoHex (wrap x y) =
    hexA (2*x.val) * hexA (2*y.val) + 3*(hexB (2*x.val) * hexB (2*y.val)) := by
  decide +kernel

theorem lastGram : ∀ x y : Letter, lastHex (wrap x y) =
    parity x.val * parity y.val := by decide +kernel

theorem hexSanity : ∀ j : Bin, |oneHex j| ≤ 2 ∧ |twoHex j| ≤ 2 ∧ |lastHex j| ≤ 1 := by
  decide +kernel

theorem gram_total {p : I → I → ℤ} (hp : Gram p) (A : Finset I) :
    0 ≤ total A (fun x y => (p x y : ℝ)) := by
  have q := hp A (fun _ => 1)
  simp only [one_mul] at q
  simp only [total]
  exact_mod_cast q

#print axioms PhaseSix.gram_const
#print axioms PhaseSix.gram_plus
#print axioms PhaseSix.gram_factor
#print axioms PhaseSix.gram_sign
#print axioms PhaseSix.oneGram
#print axioms PhaseSix.twoGram
#print axioms PhaseSix.lastGram
#print axioms PhaseSix.hexSanity
#print axioms PhaseSix.gram_total
