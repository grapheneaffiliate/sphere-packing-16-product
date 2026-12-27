import GridClass

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open Filter Topology MeasureTheory Metric
open scoped Real

def gridSet (S : Set V) : Prop := (∀ x ∈ S, onGrid x) ∧ invariant S

theorem grid_equiv {S : Set V} :
    gridSet S ↔ ∃ A : Finset Site, S=gridPacking A := by
  constructor
  · rintro ⟨fine,rep⟩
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
    exact ⟨A,eq⟩
  · rintro ⟨A,rfl⟩
    refine ⟨?_,?_⟩
    · rintro x ⟨w,_,ht⟩
      exact (fine_iff x).mpr ⟨w,ht⟩
    · rintro x ⟨w,hw,hx⟩ v hv
      refine ⟨w,hw,?_⟩
      rw [add_sub_right_comm]
      exact periods.add_mem hx ((periods_iff _).mpr hv)

def spaced (S : Set V) := S.Pairwise (fun x y => 2 ≤ dist x y)

theorem all_spacing {A : Finset Site} (h : Separates A) {x y : Site}
    (hx : x ∈ A) (hy : y ∈ A) (n : Vec) (ne : x≠y ∨ period n≠0) :
    4 ≤ ‖period n + (offset x - offset y)‖^2 := by
  have e : 24 ≤ expanded n x y := by
    by_cases a : x=y
    · subst y
      have z := expanded_self n (ne.resolve_left (not_not.mpr rfl)) x
      omega
    have z := expanded_min n x y
    have w := h x hx y hy a
    omega
  have le : (24:ℝ) ≤ expanded n x y := by exact_mod_cast e
  rw [expanded_eq] at le
  linarith

theorem layout_spaced (A : Finset Site) (h : Separates A) : Separate periods (layout A) := by
  intro i j v hv ne
  obtain ⟨n,rfl⟩ := (period_mem _).mp hv
  have t : (A.equivFin.symm i).val ≠ (A.equivFin.symm j).val ∨ period n≠0 := by
    exact ne.imp_left fun q w => q (A.equivFin.symm.injective (Subtype.ext w))
  exact all_spacing h (A.equivFin.symm i).property (A.equivFin.symm j).property n t

theorem space_iff (A : Finset Site) : spaced (gridPacking A) ↔ Separates A := by
  constructor
  · intro h x hx y hy ne
    obtain ⟨n,hn⟩ := achieved x y
    rw [show period n + (offset x-offset y)=period n+offset x-offset y by abel] at hn
    have d : period n+offset x≠offset y := by
      intro a
      rw [a,sub_self,norm_zero] at hn
      have c : (0:ℝ)<distance x y := by exact_mod_cast positive_distance _ _ ne
      linarith
    have hy' : offset y ∈ gridPacking A := ⟨y,hy,by rw [sub_self];exact periods.zero_mem⟩
    have t := h (grid_point hx n) hy' d
    change 2 ≤ dist (period n + offset x) (offset y) at t
    rw [dist_eq_norm] at t
    have a : (24:ℝ) ≤ distance x y := by nlinarith
    exact_mod_cast a
  · intro h
    rw [grid_motif]
    exact packing _ (layout_spaced A h)

theorem volume_all (A : Finset Site) (h : Separates A) :
    density (gridPacking A) = (A.card:ℝ) / 6^8 * unitVol := by
  obtain ⟨dc,z,hv⟩ := period_cell
  rw [grid_motif,physical _ (layout_spaced A h),hv]

theorem card_to_density (A : Finset Site) (h : Separates A) (ha : A.card ≤ 104976) :
    density (gridPacking A) ≤ optimum := by
  rw [volume_all A h,optimum_eq]
  have t : (A.card:ℝ) ≤ 104976 := by exact_mod_cast ha
  exact mul_le_mul_of_nonneg_right (by linarith) unit_pos.le

#print axioms PhaseSix.grid_equiv
#print axioms PhaseSix.all_spacing
#print axioms PhaseSix.layout_spaced
#print axioms PhaseSix.space_iff
#print axioms PhaseSix.volume_all
#print axioms PhaseSix.card_to_density
