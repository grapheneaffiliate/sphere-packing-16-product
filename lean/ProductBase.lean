import OrbitSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def Separates (A : Finset Site) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 24 ≤ distance x y

def radix : ℤ := 2^152

def Short (cut : ℕ) (A : Finset Site) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    distance x y=24 ∨ distance x y=36 ∨ cut<distance x y

theorem separates_short {A : Finset Site} {cut : ℕ} (c : 23 ≤ cut) (h : Short cut A) :
    Separates A := by
  intro x hx y hy hn
  have t := h x hx y hy hn
  omega

/-- Inclusive scan. The starting index is zero. -/
def allThrough : ℕ → (ℕ → Bool) → Bool
  | 0,f => f 0
  | n+1,f => f (n+1) && allThrough n f

theorem scanned (f : ℕ → Bool) (n i : ℕ) (lt : i ≤ n)
    (h : allThrough n f=true) : f i=true := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    subst i;exact h
  | succ n ih =>
    rw [allThrough,Bool.and_eq_true] at h
    by_cases a : i=n+1
    · rw [a];exact h.1
    exact ih (by omega) h.2

#print axioms PhaseSix.separates_short
#print axioms PhaseSix.scanned
