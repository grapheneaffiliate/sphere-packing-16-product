import Remove

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

structure Flip (p : I → I) (key : I → I → J) (rev : J → J) : Prop where
  turn : Function.Involutive p
  back : Function.Involutive rev
  left : ∀ x y, key (p x) y = rev (key x y)
  right : ∀ x y, key x (p y) = rev (key x y)

def tag (a b : J) : ℝ := if a=b then 1 else 0

def mass (A : Finset I) (key : I → I → J) (t : J) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, tag (key x y) t

def diff (rev : J → J) (T : Finset J) (w : J → ℝ) : ℝ :=
  ∑ t ∈ T, max 0 (w t - w (rev t))

def bill (rev : J → J) (T : Finset J) (a : J) :=
  ∑ t ∈ T, (tag a t - tag a (rev t))

variable {p : I → I} {key : I → I → J} {rev : J → J}

theorem tag_rev (inv : Function.Involutive rev) (a b : J) :
    tag (rev a) b = tag a (rev b) := by
  have e : rev a=b ↔ a=rev b := by
    constructor <;> rintro rfl <;> simp [inv _]
  simp only [tag,e]

theorem bill_flip (inv : Function.Involutive rev) (T : Finset J) (a : J) :
    bill rev T (rev a) = -bill rev T a := by
  unfold bill
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [tag_rev inv,tag_rev inv,inv,neg_sub]

theorem bill_unit (rev : J → J) (T : Finset J) (a : J) : bill rev T a ≤ 1 := by
  unfold bill
  rw [sum_sub_distrib]
  apply (sub_le_self _ (sum_nonneg fun _ _ => by unfold tag;split <;> norm_num)).trans
  simp only [tag]
  simp
  split <;> norm_num

theorem expand_bill (A : Finset I) (key : I → I → J) (rev : J → J) (T : Finset J) :
    (∑ x ∈ A, ∑ y ∈ A, bill rev T (key x y)) =
    ∑ t ∈ T, (mass A key t - mass A key (rev t)) := by
  unfold bill mass
  simp only [← sum_sub_distrib]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm]

theorem diff_signed (rev : J → J) (T : Finset J) (w : J → ℝ) :
    diff rev T w = ∑ t ∈ T.filter (fun s => w (rev s) < w s), (w t - w (rev t)) := by
  unfold diff
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact max_eq_right (by linarith)
  · exact max_eq_left (by linarith)

theorem mass_cut (h : Flip p key rev) (A : Finset I) (T : Finset J) :
    diff rev T (mass A key) ≤ ((A.card:ℝ) - (paired p A).card)^2 := by
  rw [diff_signed,← expand_bill]
  exact signed_bound p h.turn A _
    (fun x y => by rw [h.left,bill_flip h.back])
    (fun x y => by rw [h.right,bill_flip h.back])
    (fun _ _ => bill_unit _ _ _)

theorem difference_identity (h : Flip p key rev) (A : Finset I) (t : J) :
    mass A key t - mass A key (rev t) =
      mass (leftover p A) key t - mass (leftover p A) key (rev t) := by
  have v := reduce_two p h.turn A (fun x y => bill rev {t} (key x y))
    (fun x y => by rw [h.left,bill_flip h.back])
    (fun x y => by rw [h.right,bill_flip h.back])
  simpa only [expand_bill,sum_singleton] using v

#print axioms PhaseSix.tag_rev
#print axioms PhaseSix.bill_flip
#print axioms PhaseSix.bill_unit
#print axioms PhaseSix.expand_bill
#print axioms PhaseSix.diff_signed
#print axioms PhaseSix.mass_cut
#print axioms PhaseSix.difference_identity
