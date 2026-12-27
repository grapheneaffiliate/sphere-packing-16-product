import LiftSix
import VolumeMotif

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open MeasureTheory Metric Filter Topology
open scoped Real

def physicalCondition (S : Set V) :=
  ∀ u ∈ S, ∀ v ∈ S, u≠v → AllowedSquare (6 * ‖u-v‖^2)

theorem grid_point {A : Finset Site} {x : Site} (hx : x ∈ A) (n : Vec) :
    period n + offset x ∈ gridPacking A := by
  refine ⟨x,hx,?_⟩
  rw [add_sub_cancel_right]
  exact (period_mem _).mpr ⟨n,rfl⟩

theorem lift_rule {A : Finset Site} (h : Short 46 A) : physicalCondition (gridPacking A) := by
  rintro u ⟨x,hx,hu⟩ v ⟨y,hy,hv⟩ ne
  obtain ⟨n,hn⟩ := (period_mem _).mp (periods.sub_mem hu hv)
  have t : period n + (offset x-offset y) = u-v := by rw [hn];abel
  have alt : x≠y ∨ period n≠0 := by
    by_contra! hp
    rw [hp.1,sub_self,hp.2,zero_add] at t
    exact ne (sub_eq_zero.mp t.symm)
  rw [← t]
  exact all_lifts h hx hy n alt

theorem descend {A : Finset Site} (h : physicalCondition (gridPacking A)) : Short 46 A := by
  intro x hx y hy ne
  obtain ⟨n,hn⟩ := achieved x y
  rw [show period n + (offset x-offset y)=period n+offset x-offset y by abel] at hn
  have d : period n+offset x≠offset y := by
    intro a
    rw [a,sub_self,norm_zero] at hn
    have c : (0:ℝ)<distance x y := by exact_mod_cast positive_distance _ _ ne
    linarith
  have hy' : offset y ∈ gridPacking A := ⟨y,hy,by rw [sub_self];exact periods.zero_mem⟩
  have t := h _ (grid_point hx n) _ hy' d
  rw [hn,AllowedSquare] at t
  exact_mod_cast t

def layout (A : Finset Site) (i : Fin A.card) : V := offset (A.equivFin.symm i).val

theorem grid_motif (A : Finset Site) :
    gridPacking A = centers periods (layout A) := by
  ext v
  constructor
  · rintro ⟨x,hx,hu⟩
    refine ⟨A.equivFin ⟨x,hx⟩,?_⟩
    simpa only [layout,Equiv.symm_apply_apply] using hu
  · rintro ⟨i,hi⟩
    exact ⟨_,(A.equivFin.symm i).property,hi⟩

theorem grid_separated (A : Finset Site) (h : Short 46 A) :
    Separate periods (layout A) := by
  intro i j v hv ne
  obtain ⟨n,rfl⟩ := (period_mem _).mp hv
  have t : (A.equivFin.symm i).val ≠ (A.equivFin.symm j).val ∨ period n≠0 := by
    exact ne.imp_left fun q w => q (A.equivFin.symm.injective (Subtype.ext w))
  have u := all_lifts h (A.equivFin.symm i).property (A.equivFin.symm j).property n t
  unfold AllowedSquare at u
  unfold layout
  rcases u with e|e|e <;> linarith

theorem grid_spacing (A : Finset Site) (h : Short 46 A) :
    (gridPacking A).Pairwise (fun x y => 2 ≤ dist x y) := by
  rw [grid_motif]
  exact packing _ (grid_separated A h)

theorem exact_density (A : Finset Site) (h : Short 46 A) :
    density (gridPacking A) = (A.card:ℝ) / 6^8 * unitVol := by
  obtain ⟨dc,z,hv⟩ := period_cell
  rw [grid_motif,physical _ (grid_separated A h),hv]

theorem limiting_density (A : Finset Site) (h : Short 46 A) :
    Tendsto (fraction (gridPacking A)) atTop (𝓝 ((A.card:ℝ) / 6^8 * unitVol)) := by
  obtain ⟨dc,z,hv⟩ := period_cell
  rw [grid_motif,← hv]
  exact reaches _ (grid_separated A h)

def optimum : ℝ := π^8/(16 * (Nat.factorial 8:ℝ))

theorem optimum_eq : optimum = 1/16 * unitVol := by
  rw [optimum,unit_formula]
  ring

theorem physical_attained : density (gridPacking code) = optimum := by
  rw [exact_density code code_admitted,code_card,optimum_eq]
  norm_num

#print axioms PhaseSix.grid_point
#print axioms PhaseSix.lift_rule
#print axioms PhaseSix.descend
#print axioms PhaseSix.grid_motif
#print axioms PhaseSix.grid_separated
#print axioms PhaseSix.grid_spacing
#print axioms PhaseSix.exact_density
#print axioms PhaseSix.limiting_density
#print axioms PhaseSix.optimum_eq
#print axioms PhaseSix.physical_attained
