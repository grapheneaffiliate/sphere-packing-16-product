import SplitGram

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem full_price (U : Finset Bits) (C : Finset Trits) (w : Polynomial)
    (hw : 2*(weight w * 6^16)<radix) :
    0 ≤ volumePrice U C (transformed radix 4623 w) := by
  have h := lift_gram w 4624 coords 0 (crossCode U C) (fun _ => 1)
  simp only [one_mul,crossCode,sum_map,sum_product] at h
  refine le_trans h (le_of_eq ?_)
  unfold volumePrice
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
  exact (psd_eq radix (by decide +kernel) 4623 w hw (pairWord u v) (pairWord x y)).symm

def cancelCost (m : ℕ) (k : ℤ) (d : ℕ) := k - if d=0 then k*(m:ℤ) else 0

theorem cancel_sum {D : Type*} [DecidableEq D] (S : Finset (Pos → D)) (k : ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, cancelCost S.card k (ham x y))=0 := by
  refine sum_eq_zero fun x hx => ?_
  simp only [cancelCost,ham_eq_zero,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hx]
  ring

def fixedTri (n : ℕ) (f : ℕ → ℤ) (t : Form) := cancelCost n (f (triD t)) (bitD t)
def fixedBit (n : ℕ) (f : ℕ → ℤ) (t : Form) := cancelCost n (f (bitD t)) (triD t)

theorem zero_tri (U : Finset Bits) (C : Finset Trits) (f : ℕ → ℤ) :
    volumePrice U C (fixedTri U.card f) = 0 := by
  rw [price_swap]
  refine sum_eq_zero fun v _ => sum_eq_zero fun y _ => ?_
  refine Eq.trans ?_ (cancel_sum U (f (ham v y)))
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  simp only [fixedTri,typeOfPair,(ham_types u x v y).1,(ham_types u x v y).2]

theorem zero_bit (U : Finset Bits) (C : Finset Trits) (f : ℕ → ℤ) :
    volumePrice U C (fixedBit C.card f) = 0 := by
  refine sum_eq_zero fun u _ => sum_eq_zero fun x _ => ?_
  refine Eq.trans ?_ (cancel_sum C (f (ham u x)))
  refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
  simp only [fixedBit,typeOfPair,(ham_types u x v y).1,(ham_types u x v y).2]

theorem price_add (U : Finset Bits) (C : Finset Trits) (g h : Form → ℤ) :
    volumePrice U C (fun r => g r + h r) = volumePrice U C g + volumePrice U C h := by
  simp only [volumePrice,sum_add_distrib]

structure ProductPrice where
  m : ℕ
  n : ℕ
  tw : ℕ → ℤ
  wt : ℕ → ℤ
  whole : Polynomial
  two : ℕ → Polynomial
  three : ℕ → Polynomial

def goodWeight (q : ProductPrice) :=
  2*(weight q.whole * 6^16)<radix ∧ lowWeight q.two ∧ lowWeight q.three

def costPair (q : ProductPrice) (t : Form) :=
  fixedTri q.m q.tw t + fixedBit q.n q.wt t +
  transformed radix 4623 q.whole t +
  splitValue true (q.two (triD t)) t + splitValue false (q.three (bitD t)) t

theorem combined (q : ProductPrice) (h : goodWeight q)
    (U : Finset Bits) (C : Finset Trits) (hm : U.card=q.m) (hn : C.card=q.n) :
    0 ≤ volumePrice U C (costPair q) := by
  obtain ⟨a,b,c⟩ := h
  have s := full_price U C q.whole a
  have u := positive_binary U C q.two b
  have v := positive_ternary U C q.three c
  simp only [volumePrice,costPair,sum_add_distrib,←hm,←hn]
  have o := zero_tri U C q.tw
  have p := zero_bit U C q.wt
  unfold volumePrice at s u v o p
  exact add_nonneg (add_nonneg (add_nonneg (by rw [o,p];simp) s) u) v

#print axioms PhaseSix.full_price
#print axioms PhaseSix.cancel_sum
#print axioms PhaseSix.zero_tri
#print axioms PhaseSix.zero_bit
#print axioms PhaseSix.price_add
#print axioms PhaseSix.combined
