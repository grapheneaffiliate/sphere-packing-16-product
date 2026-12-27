import SignedDigit
import GramSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

abbrev Polynomial := List (ℕ × ℕ)

def coeff (T s : ℕ) : Polynomial → ℤ
  | [] => 0
  | (a,j)::q => (if s+j=T then (a:ℤ) else 0)+coeff T s q

def encode (b : ℤ) : Polynomial → ℤ
  | [] => 0
  | (a,j)::q => (a:ℤ)*b^j + encode b q

def weight : Polynomial → ℤ
  | [] => 0
  | (a,_)::q => (a:ℤ) + weight q

theorem weight_nonneg (q : Polynomial) : 0 ≤ weight q := by
  induction q with
  | nil => exact le_refl _
  | cons a l ih => exact add_nonneg (Int.natCast_nonneg a.1) ih

theorem coeff_nonneg (T s : ℕ) (q : Polynomial) : 0 ≤ coeff T s q := by
  induction q with
  | nil => exact le_refl _
  | cons a l ih =>
    cases a with
    | mk a j =>
      rw [coeff]
      exact add_nonneg (by split <;> simp) ih

theorem init_digit (b : ℤ) (hb : 1 ≤ b) (m s : ℕ) (q : Polynomial) :
    Digit b m (weight q) (b^s*encode b q) (coeff (m+1) s q) := by
  induction q with
  | nil => simpa only [weight,encode,coeff,mul_zero] using (digit_zero (b:=b) (m:=m))
  | cons a l ih =>
    rcases a with ⟨a,j⟩
    rw [weight,encode,coeff,mul_add,show b^s*((a:ℤ)*b^j)=(a:ℤ)*b^(s+j) by rw [pow_add];ring]
    exact digit_add (digit_atom hb _ (Int.natCast_nonneg a) _ _) ih

def liftCoeff (q : Polynomial) (T : ℕ) : List (Fin 16) → ℕ → Site → Site → ℤ
  | [],s,_,_ => coeff T s q
  | i::l,s,x,y =>
    let a := wrap (x i) (y i)
    liftCoeff q T l s x y
      + oneHex a * liftCoeff q T l (s+1) x y
      + twoHex a * liftCoeff q T l (s+17) x y
      + lastHex a * liftCoeff q T l (s+289) x y

theorem lift_gram (q : Polynomial) (T : ℕ) (l : List (Fin 16)) (s : ℕ) :
    Gram (liftCoeff q T l s) := by
  induction l generalizing s with
  | nil => exact gram_const _ (coeff_nonneg T s q)
  | cons i l ih =>
    have u := gram_factor (ih (s+1)) (fun x => hexA (x i).val) (fun x => hexB (x i).val)
      (fun x y => oneHex (wrap (x i) (y i))) (fun x y => oneGram _ _)
    have v := gram_factor (ih (s+17)) (fun x => hexA (2*(x i).val)) (fun x => hexB (2*(x i).val))
      (fun x y => twoHex (wrap (x i) (y i))) (fun x y => twoGram _ _)
    have w := gram_sign (ih (s+289)) (fun x => parity (x i).val)
      (fun x y => lastHex (wrap (x i) (y i))) (fun x y => lastGram _ _)
    exact gram_plus (gram_plus (gram_plus (ih s) u) v) w

def atom (b : ℤ) (a : Bin) := 1 + oneHex a*b + twoHex a*b^17 + lastHex a*b^289

def parallel (b : ℤ) (l : List (Fin 16)) (x y : Site) :=
  (l.map fun i => atom b (wrap (x i) (y i))).prod

theorem accumulate {b w u : ℤ} {m s : ℕ} (hb : 1 ≤ b) (hw : 0 ≤ w)
    (a : Bin) {f : ℕ → ℤ} (h : ∀ j, Digit b m w (b^j*u) (f j)) :
    Digit b m (w*6) (b^s*(atom b a*u))
      (f s + oneHex a*f (s+1) + twoHex a*f (s+17) + lastHex a*f (s+289)) := by
  have t := digit_add (digit_add (digit_add (h s) (digit_mul (h (s+1)) (oneHex a)))
    (digit_mul (h (s+17)) (twoHex a))) (digit_mul (h (s+289)) (lastHex a))
  have hh := hexSanity a
  have e : w + |oneHex a| * w + |twoHex a| * w + |lastHex a| * w ≤ w*6 := by
    linarith only [mul_le_mul_of_nonneg_right hh.1 hw,
      mul_le_mul_of_nonneg_right hh.2.1 hw,mul_le_mul_of_nonneg_right hh.2.2 hw]
  have d := digit_grow hb t e
  convert d using 1
  rw [pow_add,pow_add,pow_add]
  unfold atom
  ring

theorem lift_digit (b : ℤ) (hb : 1 ≤ b) (m : ℕ) (q : Polynomial) (l : List (Fin 16))
    (s : ℕ) (x y : Site) :
    Digit b m (weight q*6^l.length) (b^s*(parallel b l x y*encode b q))
      (liftCoeff q (m+1) l s x y) := by
  induction l generalizing s with
  | nil =>
    simpa only [List.length_nil,pow_zero,mul_one,parallel,List.map_nil,List.prod_nil,one_mul,
      liftCoeff] using init_digit b hb m s q
  | cons i l ih =>
    have h : 0 ≤ weight q*6^l.length := mul_nonneg (weight_nonneg q) (by positivity)
    have t := accumulate (s:=s) (f:=fun r => liftCoeff q (m+1) l r x y) hb h
      (wrap (x i) (y i)) ih
    rw [List.length_cons,pow_succ,←mul_assoc]
    rw [show parallel b (i::l) x y = atom b (wrap (x i) (y i))*parallel b l x y by
      simp only [parallel,List.map_cons,List.prod_cons],mul_assoc (atom _ _)]
    exact t

#print axioms PhaseSix.weight_nonneg
#print axioms PhaseSix.coeff_nonneg
#print axioms PhaseSix.init_digit
#print axioms PhaseSix.lift_gram
#print axioms PhaseSix.accumulate
#print axioms PhaseSix.lift_digit
