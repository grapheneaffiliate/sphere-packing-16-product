import Expansion
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

structure Form where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def hist (x y : Site) : Form :=
  ⟨shape x y 0,shape x y 1,shape x y 2,shape x y 3⟩

def rev (t : Form) : Form := ⟨t.d,t.c,t.b,t.a⟩

def col (b : ℤ) (t : Form) :=
  atom b 0 ^ t.a * atom b 1 ^ t.b * atom b 2 ^ t.c * atom b 3 ^ t.d

theorem collected (f : Bin → ℤ) (x y : Site) :
    (∏ i, f (wrap (x i) (y i))) = ∏ j : Bin, f j ^ shape x y j := by
  have a : ∀ j : Bin, f j ^ shape x y j =
      ∏ i, if wrap (x i) (y i) = j then f j else 1 := by
    intro j
    rw [← prod_filter, prod_const]
    rfl
  simp only [a]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_ite_eq,ite_eq_left (mem_univ _)]

def coords : List (Fin 16) := (univ : Finset (Fin 16)).toList

theorem coords_len : coords.length=16 := by simp [coords]

theorem parallel_eq (b : ℤ) (x y : Site) : parallel b coords x y=col b (hist x y) := by
  rw [parallel,coords,← List.prod_toFinset _ (nodup_toList _),toList_toFinset]
  rw [collected,Fin.prod_univ_four]
  rfl

def transformed (b : ℤ) (m : ℕ) (q : Polynomial) (t : Form) :=
  readDigit b m (col b t * encode b q)

theorem psd_eq (b : ℤ) (hb : 1 ≤ b) (m : ℕ) (q : Polynomial)
    (hw : 2*(weight q * 6^16) < b) (x y : Site) :
    transformed b m q (hist x y) = liftCoeff q (m+1) coords 0 x y := by
  have h := lift_digit b hb m q coords 0 x y
  rw [pow_zero,one_mul,parallel_eq,coords_len] at h
  exact digit_read hb h hw

theorem psd_certificate (b : ℤ) (hb : 1 ≤ b) (m : ℕ) (q : Polynomial)
    (hw : 2*(weight q * 6^16) < b) (A : Finset Site) :
    0 ≤ total A (fun x y => (transformed b m q (hist x y) : ℝ)) := by
  simp only [psd_eq b hb m q hw]
  exact gram_total (lift_gram q (m+1) coords 0) A

def distance (x y : Site) := ∑ i, (wrap (x i) (y i)).val^2

def distOf (t : Form) : ℕ := t.b+4*t.c+9*t.d

theorem histogram_sum (f : Bin → ℕ) (x y : Site) :
    (∑ i, f (wrap (x i) (y i))) = ∑ j : Bin, shape x y j * f j := by
  have a : ∀ j : Bin, shape x y j*f j =
      ∑ i, if wrap (x i) (y i)=j then f j else 0 := by
    intro j
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  simp only [a]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]

theorem hist_size (x y : Site) :
    (hist x y).a+(hist x y).b+(hist x y).c+(hist x y).d=16 := by
  have t := histogram_sum (fun _ => 1) x y
  rw [Fin.sum_univ_four] at t
  simpa [hist] using t.symm

theorem oriented (x y : Site) : distOf (hist x y)=distance x y := by
  have t := histogram_sum (fun j => j.val^2) x y
  rw [Fin.sum_univ_four] at t
  rw [distance, t]
  simp only [distOf,hist]
  change _ = shape x y 0 * 0^2 + shape x y 1 * 1^2 + shape x y 2 * 2^2 + shape x y 3 * 3^2
  ring

theorem rev_left (x y : Site) : hist (opposite x) y=rev (hist x y) := by
  simp only [hist,torus_flip.left]
  rfl

theorem rev_right (x y : Site) : hist x (opposite y)=rev (hist x y) := by
  simp only [hist,torus_flip.right]
  rfl

theorem same : ∀ a b, wrap a b=0 ↔ a=b := by decide +kernel

theorem at_all (x y : Site) (j : Bin) : shape x y j=16 ↔ ∀ i, wrap (x i) (y i)=j := by
  unfold shape
  constructor
  · intro h
    apply fun i => filter_card_eq (s:=univ) (p:=fun i => wrap (x i) (y i)=j)
      (by rw [h,card_univ,Fintype.card_fin]) i (mem_univ _)
  · intro h;simp [h]

theorem diagonal (x y : Site) : (hist x y).a=16 ↔ x=y := by
  change shape x y 0=16 ↔ _
  rw [at_all]
  simp only [same,funext_iff]

theorem across (x y : Site) : (hist x y).d=16 ↔ opposite x=y := by
  change shape x y 3=16 ↔ _
  rw [at_all]
  simp only [max_bin,funext_iff,opposite]
  exact forall_congr' fun _ => eq_comm

#print axioms PhaseSix.collected
#print axioms PhaseSix.coords_len
#print axioms PhaseSix.parallel_eq
#print axioms PhaseSix.psd_eq
#print axioms PhaseSix.psd_certificate
#print axioms PhaseSix.histogram_sum
#print axioms PhaseSix.hist_size
#print axioms PhaseSix.oriented
#print axioms PhaseSix.rev_left
#print axioms PhaseSix.rev_right
#print axioms PhaseSix.same
#print axioms PhaseSix.at_all
#print axioms PhaseSix.diagonal
#print axioms PhaseSix.across
