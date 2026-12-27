import GroupCRT
import AllSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

/-- The bracket uses actual centre coordinates, with no short-shell hypothesis. -/
def bracket (L : AddSubgroup V) :=
  (∀ x ∈ L, onGrid x) ∧ ∀ x ∈ periods, x ∈ L

def closedGroup {D : Type*} [AddCommGroup D] (S : Set D) (z : 0 ∈ S)
    (s : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S) : AddSubgroup D where
  carrier := S
  zero_mem' := z
  neg_mem' hx := by simpa only [zero_sub] using s 0 z _ hx
  add_mem' {x y} hx hy := by
    have e : -y ∈ S := by simpa only [zero_sub] using s 0 z _ hy
    simpa only [sub_neg_eq_add] using s x hx _ e

theorem offset_zero : offset 0=0 := by
  apply PiLp.ext
  intro i
  change ((0:ℕ):ℝ)/side=0
  simp

theorem carry_letter : ∀ a b : Letter, (6:ℤ) ∣ (a.val:ℤ) - b.val - (a-b).val :=
  by decide +kernel

theorem shift_offset (w z : Site) : offset w-offset z-offset (w-z) ∈ periods := by
  apply (periods_iff _).mpr
  intro i
  obtain ⟨k,hk⟩ := carry_letter (w i) (z i)
  have c : ((w i).val:ℝ) - (z i).val - (w i-z i).val=6*(k:ℝ) := by exact_mod_cast hk
  refine ⟨k,?_⟩
  change ((w i).val:ℝ)/side-((z i).val:ℝ)/side-((w i-z i).val:ℝ)/side=side*(k:ℝ)
  rw [←sub_div,←sub_div,c,div_eq_iff side_pos.ne']
  nlinarith only [congrArg (fun r : ℝ => r*(k:ℝ)) side_square]

def residues (L : AddSubgroup V) (h : bracket L) : AddSubgroup Site :=
  closedGroup {x | offset x ∈ L} (by change offset 0 ∈ L;rw [offset_zero];exact L.zero_mem) (by
    intro x hx y hy
    have r := L.sub_mem (L.sub_mem (show offset x ∈ L from hx) (show offset y ∈ L from hy))
      (h.2 _ (shift_offset x y))
    rw [sub_sub_cancel] at r
    exact r)

theorem lattice_words (L : AddSubgroup V) (h : bracket L) :
    (L:Set V)=gridPacking (wordsOf (residues L h)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := (fine_iff x).mp (h.1 x hx)
    refine ⟨w,words_mem.mpr ?_,hw⟩
    have e := L.sub_mem hx (h.2 _ hw)
    rw [sub_sub_cancel] at e
    exact e
  · rintro ⟨w,hw,he⟩
    have t : offset w ∈ L := (words_mem (H:=residues L h) (x:=w)).mp hw
    have q := L.add_mem (h.2 _ he) t
    rwa [sub_add_cancel] at q

def liftGroup (H : AddSubgroup Site) : AddSubgroup V :=
  closedGroup (gridPacking (wordsOf H)) (by
    refine ⟨0,words_mem.mpr H.zero_mem,?_⟩
    rw [offset_zero,sub_zero]; exact periods.zero_mem) (by
    rintro x ⟨w,hw,ex⟩ y ⟨v,hv,ey⟩
    refine ⟨w-v,words_mem.mpr (H.sub_mem (words_mem.mp hw) (words_mem.mp hv)),?_⟩
    have q := periods.add_mem (periods.sub_mem ex ey) (shift_offset w v)
    convert q using 1
    abel)

theorem lift_bracket (H : AddSubgroup Site) : bracket (liftGroup H) := by
  constructor
  · rintro x ⟨w,_,hx⟩
    exact (fine_iff x).mpr ⟨w,hx⟩
  · intro x hx
    refine ⟨0,words_mem.mpr H.zero_mem,?_⟩
    rwa [offset_zero,sub_zero]

theorem lift_group_eq (H : AddSubgroup Site) :
    (liftGroup H : Set V)=gridPacking (wordsOf H) := rfl

#print axioms PhaseSix.offset_zero
#print axioms PhaseSix.carry_letter
#print axioms PhaseSix.shift_offset
#print axioms PhaseSix.lattice_words
#print axioms PhaseSix.lift_bracket
#print axioms PhaseSix.lift_group_eq
