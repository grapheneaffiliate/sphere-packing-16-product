import Remove

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

/-- A signed digit at position m+1, with a bound on it and on the low part. -/
def Digit (b : ℤ) (m : ℕ) (w e v : ℤ) : Prop :=
  ∃ l h : ℤ, e=l+b^(m+1)*(v+b*h) ∧ |l| ≤ w*b^m ∧ |v| ≤ w

def readDigit (b : ℤ) (m : ℕ) (e : ℤ) :=
  ((e+b^(m+1)/2)/b^(m+1)+b/2)%b-b/2

variable {b w e v w' e' v' : ℤ} {m : ℕ}

theorem digit_add (h : Digit b m w e v) (k : Digit b m w' e' v') :
    Digit b m (w+w') (e+e') (v+v') := by
  obtain ⟨x,y,rfl,hx,hv⟩ := h
  obtain ⟨s,t,rfl,hs,hu⟩ := k
  refine ⟨x+s,y+t,by ring,?_,(abs_add_le _ _).trans (add_le_add hv hu)⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hs)

theorem digit_mul (h : Digit b m w e v) (c : ℤ) :
    Digit b m (|c| * w) (c*e) (c*v) := by
  obtain ⟨x,y,rfl,hx,hv⟩ := h
  refine ⟨c*x,c*y,by ring,?_,?_⟩
  · rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg c)

theorem digit_grow (hb : 1 ≤ b) (h : Digit b m w e v) (k : w ≤ w') :
    Digit b m w' e v := by
  obtain ⟨x,y,rfl,hx,hv⟩ := h
  exact ⟨x,y,rfl,hx.trans (mul_le_mul_of_nonneg_right k
    (pow_nonneg (le_trans zero_le_one hb) m)),hv.trans k⟩

theorem digit_zero : Digit b m 0 0 0 := by exact ⟨0,0,by simp⟩

theorem digit_atom (hb : 1 ≤ b) (c : ℤ) (hc : 0 ≤ c) (s m : ℕ) :
    Digit b m c (c*b^s) (if s=m+1 then c else 0) := by
  have p : 0 ≤ b := le_trans zero_le_one hb
  have h : 0 ≤ c*b^m := mul_nonneg hc (pow_nonneg p _)
  rcases lt_trichotomy s (m+1) with a|a|a
  · rw [ite_eq_right a.ne]
    refine ⟨c*b^s,0,by ring,?_,by simpa only [abs_zero] using hc⟩
    rw [abs_of_nonneg (mul_nonneg hc (pow_nonneg p _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) hc
  · subst s
    rw [ite_eq_left rfl]
    exact ⟨0,0,by ring,by rw [abs_zero];exact h,le_of_eq (abs_of_nonneg hc)⟩
  · rw [ite_eq_right (Ne.symm a.ne)]
    refine ⟨0,c*b^(s-(m+2)),?_,by rw [abs_zero];exact h,by rw [abs_zero];exact hc⟩
    have q : b^s=b^(m+1)*b*b^(s-(m+2)) := by
      rw [← pow_succ,← pow_add]
      congr 1
      omega
    rw [q]
    ring

theorem digit_read (hb : 1 ≤ b) (h : Digit b m w e v) (n : 2*w < b) :
    readDigit b m e = v := by
  obtain ⟨x,y,rfl,hx,hv⟩ := h
  have hp : 0 < b := by omega
  have hn := mul_lt_mul_of_pos_right n (pow_pos hp m)
  have ht : 2*(w*b^m)<b^(m+1) := by rw [pow_succ];linarith only [hn]
  have ht' : 0 < b^(m+1) := pow_pos hp _
  rcases abs_le.mp hx with ⟨hx1,hx2⟩
  rcases abs_le.mp hv with ⟨hv1,hv2⟩
  have lx : (x+b^(m+1)/2)/b^(m+1)=0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have vx : (v+b/2)%b=v+b/2 := Int.emod_eq_of_lt (by omega) (by omega)
  unfold readDigit
  rw [add_right_comm x,Int.add_mul_ediv_left _ _ ht'.ne',lx,zero_add,
    add_right_comm v,Int.add_mul_emod_self_left,vx,add_sub_cancel_right]

#print axioms PhaseSix.digit_add
#print axioms PhaseSix.digit_mul
#print axioms PhaseSix.digit_grow
#print axioms PhaseSix.digit_zero
#print axioms PhaseSix.digit_atom
#print axioms PhaseSix.digit_read
