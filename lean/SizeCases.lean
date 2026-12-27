import GroupCRT
import ScanProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

/-- Pure inequalities on sizes. They also address many nonlinear sizes. -/
def covered (m n : ℕ) : Prop :=
  (1≤m ∧ 177147≤n) ∨ (2≤m ∧ 59049≤n) ∨ (8≤m ∧ 19683≤n) ∨
  (32≤m ∧ 6561≤n) ∨ (64≤m ∧ 2187≤n) ∨ (256≤m ∧ 729≤n) ∨
  (512≤m ∧ 243≤n) ∨ (2048≤m ∧ 81≤n) ∨ (4096≤m ∧ 1≤n)

instance (m n : ℕ) : Decidable (covered m n) := by unfold covered;infer_instance

theorem size_test : ∀ i j : Fin 17, 2^i.val*3^j.val≤104976 ∨ covered (2^i.val) (3^j.val) :=
  by decide +kernel

theorem cap_index {p i : ℕ} (a : 1<p) (t : p^i≤p^16) : i≤16 := by
  by_contra! h
  exact (not_lt.mpr t) (Nat.pow_lt_pow_right a h)

theorem size_cases {U : Finset Bits} {C : Finset Trits} {a b : ℕ}
    (ha : U.card=2^a) (hb : C.card=3^b) :
    U.card*C.card≤104976 ∨ covered U.card C.card := by
  have u := card_le_univ U
  have v := card_le_univ C
  rw [ha,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at u
  rw [hb,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at v
  have e := cap_index (by decide) u
  have f := cap_index (by decide) v
  rw [ha,hb]
  exact size_test ⟨a,by omega⟩ ⟨b,by omega⟩

/-- The nine tests by themselves leave open non-prime-power sizes. -/
theorem limits_of_coverage :
    104976 < 16 * 6562 ∧ ¬covered 16 6562 ∧
    104976 < 17 * 6176 ∧ ¬covered 17 6176 := by decide +kernel

#print axioms PhaseSix.size_test
#print axioms PhaseSix.cap_index
#print axioms PhaseSix.size_cases
#print axioms PhaseSix.limits_of_coverage
