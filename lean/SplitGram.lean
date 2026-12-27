import SplitColumn

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem binary_psd (w : Polynomial) (T s : ℕ) (l : List Pos) (v y : Trits) :
    Gram (fun u x => splitCoeff true w T l s (pairWord u v) (pairWord x y)) := by
  induction l generalizing s with
  | nil => exact gram_const _ (coeff_nonneg _ _ _)
  | cons i l ih =>
    let j : ℕ := if v i=y i then 17 else 1
    have f := gram_sign (ih (s+j)) (fun u => parity (u i).val)
      (fun u x => factor true (wrap (pairWord u v i) (pairWord x y i)))
      (fun u x => (factors_fixed (u i) (x i) (v i) (y i)).1)
    have e : ∀ u x : Bits,
        stepExp true (wrap (pairWord u v i) (pairWord x y i))=j :=
      fun u x => (steps_fixed (u i) (x i) (v i) (y i)).1
    simp only [splitCoeff,e]
    exact gram_plus (ih s) f

theorem ternary_psd (w : Polynomial) (T s : ℕ) (l : List Pos) (u x : Bits) :
    Gram (fun v y => splitCoeff false w T l s (pairWord u v) (pairWord x y)) := by
  induction l generalizing s with
  | nil => exact gram_const _ (coeff_nonneg _ _ _)
  | cons i l ih =>
    let j : ℕ := if u i=x i then 17 else 1
    have f := gram_factor (ih (s+j)) (fun v => hexA (2*(v i).val))
      (fun v => hexB (2*(v i).val))
      (fun v y => factor false (wrap (pairWord u v i) (pairWord x y i)))
      (fun v y => (factors_fixed (u i) (x i) (v i) (y i)).2)
    have e : ∀ v y : Trits,
        stepExp false (wrap (pairWord u v i) (pairWord x y i))=j :=
      fun v y => (steps_fixed (u i) (x i) (v i) (y i)).2
    simp only [splitCoeff,e]
    exact gram_plus (ih s) f

def volumePrice (U : Finset Bits) (C : Finset Trits) (q : Form → ℤ) :=
  ∑ u ∈ U, ∑ x ∈ U, ∑ v ∈ C, ∑ y ∈ C, q (typeOfPair u x v y)

theorem price_swap (U : Finset Bits) (C : Finset Trits) (q : Form → ℤ) :
    volumePrice U C q = ∑ v ∈ C, ∑ y ∈ C, ∑ u ∈ U, ∑ x ∈ U, q (typeOfPair u x v y) := by
  unfold volumePrice
  refine Eq.trans (sum_congr rfl fun u _ => sum_comm (s:=U) (t:=C)) ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  refine Eq.trans (sum_congr rfl fun u _ => sum_comm (s:=U) (t:=C)) ?_
  rw [sum_comm]

def lowWeight (w : ℕ → Polynomial) := ∀ k ≤ 16, 2*(weight (w k)*3^16)<radix

theorem ham_le {D : Type*} [DecidableEq D] (x y : Pos → D) : ham x y ≤ 16 := by
  exact le_trans (card_le_univ _) (by simp [Pos])

theorem positive_binary (U : Finset Bits) (C : Finset Trits) (w : ℕ → Polynomial)
    (hw : lowWeight w) :
    0 ≤ volumePrice U C (fun t => splitValue true (w (triD t)) t) := by
  rw [price_swap]
  refine sum_nonneg fun v _ => sum_nonneg fun y _ => ?_
  have h := binary_psd (w (ham v y)) 272 0 coords v y U (fun _ => 1)
  simp only [one_mul] at h
  refine le_trans h (le_of_eq ?_)
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  dsimp only [typeOfPair]
  rw [(ham_types u x v y).2,split_eq _ _ (hw _ (ham_le v y))]

theorem positive_ternary (U : Finset Bits) (C : Finset Trits) (w : ℕ → Polynomial)
    (hw : lowWeight w) :
    0 ≤ volumePrice U C (fun t => splitValue false (w (bitD t)) t) := by
  refine sum_nonneg fun u _ => sum_nonneg fun x _ => ?_
  have h := ternary_psd (w (ham u x)) 272 0 coords u x C (fun _ => 1)
  simp only [one_mul] at h
  refine le_trans h (le_of_eq ?_)
  refine sum_congr rfl fun v _ => sum_congr rfl fun y _ => ?_
  dsimp only [typeOfPair]
  rw [(ham_types u x v y).1,split_eq _ _ (hw _ (ham_le u x))]

#print axioms PhaseSix.binary_psd
#print axioms PhaseSix.ternary_psd
#print axioms PhaseSix.price_swap
#print axioms PhaseSix.ham_le
#print axioms PhaseSix.positive_binary
#print axioms PhaseSix.positive_ternary
