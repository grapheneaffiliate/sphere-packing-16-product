import PeriodicSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open scoped Real

def onGrid (x : V) : Prop := ∀ i, ∃ k : ℤ, side*x i=(k:ℝ)

def invariant (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ v : V, (∀ i, ∃ n : ℤ, v i=side*(n:ℝ)) → x+v ∈ S

def belongs (S : Set V) : Prop :=
  (∀ x ∈ S, onGrid x) ∧ invariant S ∧ physicalCondition S

theorem periods_iff (v : V) : v ∈ periods ↔ ∀ i, ∃ n : ℤ, v i=side*(n:ℝ) := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := (period_mem _).mp h
    exact fun i => ⟨n i,period_at _ _⟩
  · intro h
    choose n hn using h
    apply (period_mem _).mpr
    exact ⟨n,PiLp.ext fun i => (period_at n i).trans (hn i).symm⟩

theorem fine_iff (x : V) : onGrid x ↔ ∃ w : Site, x-offset w ∈ periods := by
  have u := side_pos.ne'
  constructor
  · intro h
    choose k e using h
    let w : Site := fun i => ⟨(k i%6).toNat,by omega⟩
    refine ⟨w,(periods_iff _).mpr fun i => ⟨k i/6,?_⟩⟩
    have a : (k i:ℝ) = ((w i).val:ℝ) + 6*((k i/6:ℤ):ℝ) := by
      exact_mod_cast (show k i=((w i).val:ℤ)+6*(k i/6) by dsimp only [w];omega)
    apply mul_left_cancel₀ u
    change side*(x i-((w i).val:ℝ)/side)=side*(side*((k i/6:ℤ):ℝ))
    rw [mul_sub,e i,mul_div_cancel₀ _ u,←mul_assoc,←sq,side_square]
    linarith only [a]
  · rintro ⟨w,h⟩ i
    obtain ⟨n,hn⟩ := (periods_iff _).mp h i
    change x i-((w i).val:ℝ)/side=side*(n:ℝ) at hn
    refine ⟨(w i).val+6*n,?_⟩
    have q := congrArg (side*·) hn
    dsimp only at q
    rw [mul_sub,mul_div_cancel₀ _ u,←mul_assoc,←sq,side_square] at q
    push_cast
    linarith only [q]

theorem characterize {S : Set V} :
    belongs S ↔ ∃ A : Finset Site, S=gridPacking A ∧ Short 46 A := by
  constructor
  · rintro ⟨fine,rep,sh⟩
    let A := univ.filter (fun w => offset w ∈ S)
    have eq : S = gridPacking A := by
      ext x
      constructor
      · intro h
        obtain ⟨w,hw⟩ := (fine_iff x).mp (fine x h)
        refine ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,hw⟩
        have e := rep x h _ ((periods_iff _).mp (periods.neg_mem hw))
        rwa [neg_sub,add_sub_cancel] at e
      · rintro ⟨w,hw,hh⟩
        have e := rep (offset w) (mem_filter.mp hw).2 _ ((periods_iff _).mp hh)
        rwa [add_sub_cancel] at e
    exact ⟨A,eq,descend (eq ▸ sh)⟩
  · rintro ⟨A,rfl,h⟩
    refine ⟨?_,?_,lift_rule h⟩
    · rintro x ⟨w,_,ht⟩
      exact (fine_iff x).mpr ⟨w,ht⟩
    · rintro x ⟨w,hw,hx⟩ v hv
      refine ⟨w,hw,?_⟩
      rw [add_sub_right_comm]
      exact periods.add_mem hx ((periods_iff _).mpr hv)

#print axioms PhaseSix.periods_iff
#print axioms PhaseSix.fine_iff
#print axioms PhaseSix.characterize
