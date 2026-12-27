import ProjectCRT
import ProductBase

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

/-- The exponent records coordinates inside and outside the fixed support. -/
def stepExp (binary : Bool) (a : Bin) : ℕ := if flag (!binary) a=1 then 1 else 17
def factor (binary : Bool) (a : Bin) : ℤ := if binary then lastHex a else twoHex a

def splitCoeff (p : Bool) (w : Polynomial) (T : ℕ) : List Pos → ℕ → Site → Site → ℤ
  | [],s,_,_ => coeff T s w
  | i::l,s,x,y =>
    let a := wrap (x i) (y i)
    splitCoeff p w T l s x y + factor p a * splitCoeff p w T l (s+stepExp p a) x y

def splitAtom (p : Bool) (b : ℤ) (a : Bin) := 1 + factor p a * b^stepExp p a

def splitProd (p : Bool) (b : ℤ) (l : List Pos) (x y : Site) :=
  (l.map fun i => splitAtom p b (wrap (x i) (y i))).prod

def splitColumn (p : Bool) (b : ℤ) (t : Form) :=
  splitAtom p b 0 ^ t.a * splitAtom p b 1 ^ t.b *
  splitAtom p b 2 ^ t.c * splitAtom p b 3 ^ t.d

theorem split_group (p : Bool) (b : ℤ) (x y : Site) :
    splitProd p b coords x y = splitColumn p b (hist x y) := by
  rw [splitProd,coords,← List.prod_toFinset _ (nodup_toList _),toList_toFinset]
  rw [collected,Fin.prod_univ_four]
  rfl

theorem split_step {b w u : ℤ} {m s : ℕ} (hb : 1 ≤ b) (hw : 0 ≤ w)
    (p : Bool) (a : Bin) {f : ℕ → ℤ} (h : ∀ j, Digit b m w (b^j*u) (f j)) :
    Digit b m (w*3) (b^s*(splitAtom p b a*u))
      (f s + factor p a*f (s+stepExp p a)) := by
  have t := digit_add (h s) (digit_mul (h (s+stepExp p a)) (factor p a))
  have ha : |factor p a| ≤ 2 := by
    cases p
    · exact (hexSanity a).2.1
    · exact (hexSanity a).2.2.trans (by decide)
  have e : w + |factor p a| * w ≤ w*3 := by
    linarith only [mul_le_mul_of_nonneg_right ha hw]
  have d := digit_grow hb t e
  convert d using 1
  rw [pow_add]
  unfold splitAtom
  ring

theorem split_digit (p : Bool) (b : ℤ) (hb : 1 ≤ b) (m : ℕ) (q : Polynomial)
    (l : List Pos) (s : ℕ) (x y : Site) :
    Digit b m (weight q*3^l.length) (b^s*(splitProd p b l x y*encode b q))
      (splitCoeff p q (m+1) l s x y) := by
  induction l generalizing s with
  | nil =>
    simpa only [List.length_nil,pow_zero,mul_one,splitProd,List.map_nil,List.prod_nil,
      one_mul,splitCoeff] using init_digit b hb m s q
  | cons i l ih =>
    have h : 0 ≤ weight q*3^l.length := mul_nonneg (weight_nonneg q) (by positivity)
    have t := split_step (s:=s) (f:=fun r => splitCoeff p q (m+1) l r x y) hb h p
      (wrap (x i) (y i)) ih
    rw [List.length_cons,pow_succ,←mul_assoc]
    rw [show splitProd p b (i::l) x y =
      splitAtom p b (wrap (x i) (y i))*splitProd p b l x y by
      simp only [splitProd,List.map_cons,List.prod_cons],mul_assoc (splitAtom _ _ _)]
    exact t

def splitValue (p : Bool) (q : Polynomial) (t : Form) : ℤ :=
  readDigit radix 271 (splitColumn p radix t * encode radix q)

theorem split_eq (p : Bool) (q : Polynomial) (hw : 2*(weight q*3^16)<radix) (x y : Site) :
    splitValue p q (hist x y) = splitCoeff p q 272 coords 0 x y := by
  have h := split_digit p radix (by decide +kernel) 271 q coords 0 x y
  rw [pow_zero,one_mul,split_group,coords_len] at h
  exact digit_read (by decide +kernel) h hw

theorem steps_fixed : ∀ u x v y,
    stepExp true (wrap (joinLetter u v) (joinLetter x y)) = (if v=y then 17 else 1) ∧
    stepExp false (wrap (joinLetter u v) (joinLetter x y)) = (if u=x then 17 else 1) :=
  by decide +kernel

theorem factors_fixed : ∀ u x v y,
    factor true (wrap (joinLetter u v) (joinLetter x y)) = parity u.val*parity x.val ∧
    2*factor false (wrap (joinLetter u v) (joinLetter x y)) =
      hexA (2*v.val)*hexA (2*y.val)+3*(hexB (2*v.val)*hexB (2*y.val)) := by decide +kernel

#print axioms PhaseSix.split_group
#print axioms PhaseSix.split_step
#print axioms PhaseSix.split_digit
#print axioms PhaseSix.split_eq
#print axioms PhaseSix.steps_fixed
#print axioms PhaseSix.factors_fixed
