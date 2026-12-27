import CostProduct
import ProductBase
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

def checkWeight (q : ProductPrice) :=
  decide (2*(weight q.whole * 6^16)<radix) &&
  allThrough 16 (fun k => decide (2*(weight (q.two k)*3^16)<radix)) &&
  allThrough 16 (fun k => decide (2*(weight (q.three k)*3^16)<radix))

theorem weight_ok (q : ProductPrice) (h : checkWeight q=true) : goodWeight q := by
  simp only [checkWeight,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,fun k e => of_decide_eq_true (scanned _ _ k e h.1.2),
      fun k e => of_decide_eq_true (scanned _ _ k e h.2)⟩

def checkCol (q : ProductPrice) (t : Form) :=
  if permittedProduct q.m t then decide (costPair q t<0) else true

def checkBlock (q : ProductPrice) (a : ℕ) :=
  allThrough (16-a) fun b => allThrough (16-a-b) fun c =>
    checkCol q ⟨a,b,c,16-a-b-c⟩

def negativeOn (q : ProductPrice) : Prop :=
  ∀ t : Form, t.a+t.b+t.c+t.d=16 → permittedProduct q.m t → costPair q t<0

theorem all_negative (q : ProductPrice) (h : ∀ k ≤ 16, checkBlock q k=true) :
    negativeOn q := by
  rintro ⟨a,b,c,d⟩ e
  change a+b+c+d=16 at e
  have t := h a (by omega)
  unfold checkBlock at t
  have h2 := scanned _ _ b (by omega) t
  have h3 := scanned _ _ c (by omega) h2
  rw [show 16-a-b-c=d by omega] at h3
  intro w
  simpa only [checkCol,ite_eq_left w,decide_eq_true_eq] using h3

theorem strictly_negative {f : I → ℤ} {A : Finset I} (hn : A.Nonempty)
    (h : ∀ x ∈ A, f x<0) : (∑ x ∈ A, f x)<0 := by
  have e : (∑ x ∈ A, f x)<∑ _ ∈ A, (0:ℤ) :=
    sum_lt_sum (fun x hx => (h x hx).le) (hn.imp fun x hx => ⟨hx,h x hx⟩)
  simpa using e

def forbidden (m n : ℕ) :=
  ∀ U : Finset Bits, ∀ C : Finset Trits,
    Separates (crossCode U C) → m ≤ U.card → n ≤ C.card → False

theorem rule_out (q : ProductPrice) (w : goodWeight q) (small : negativeOn q)
    (a : 0<q.m) (b : 0<q.n) : forbidden q.m q.n := by
  intro U C h h1 h2
  obtain ⟨U',hu,eu⟩ := exists_subset_card_eq h1
  obtain ⟨C',hv,ev⟩ := exists_subset_card_eq h2
  have hp := combined q w U' C' eu ev
  have pu : U'.Nonempty := card_pos.mp (eu.symm ▸ a)
  have pv : C'.Nonempty := card_pos.mp (ev.symm ▸ b)
  have s := cross_separated h hu hv
  apply (not_lt.mpr hp)
  refine strictly_negative pu fun u u' => strictly_negative pu fun x x' =>
    strictly_negative pv fun v v' => strictly_negative pv fun y y' => ?_
  have t := product_column s u' x' v' y'
  rw [eu] at t
  exact small _ (hist_size _ _) t

#print axioms PhaseSix.weight_ok
#print axioms PhaseSix.all_negative
#print axioms PhaseSix.strictly_negative
#print axioms PhaseSix.rule_out
