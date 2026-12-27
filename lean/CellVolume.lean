import CodeGroup

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open MeasureTheory

/-- The middle group is a full lattice without any assumption of discreteness or full rank. -/
def between (L : Submodule ℤ V) : Prop :=
  bracket L.toAddSubgroup ∧ spaced (L:Set V)

theorem lattice_structure (L : Submodule ℤ V) (h : between L) :
    ∃ dc : DiscreteTopology L, @IsZLattice ℝ _ (E:=V) _ _ L dc := by
  let dc : DiscreteTopology L :=
    DiscreteTopology.of_forall_le_dist (show (0:ℝ)<2 by norm_num)
      (fun x y e => h.2 x.property y.property (fun p => e (Subtype.ext p)))
  obtain ⟨d,z,_⟩ := period_cell
  refine ⟨dc,⟨eq_top_iff.mpr ?_⟩⟩
  rw [←z.span_top]
  exact Submodule.span_mono (fun _ he => h.1.2 _ he)

theorem one_cell (L : Submodule ℤ V) (h : between L) :
    density (L:Set V)=1 / ZLattice.covolume L volume * unitVol := by
  obtain ⟨d,z⟩ := lattice_structure L h
  let p : Fin 1 → V := fun _ => 0
  have e : (L:Set V)=centers L p := by
    ext x; simp [centers,p]
  have q : Separate L p := by
    intro i j v hv hv'
    have y := hv'.resolve_left (not_not.mpr (Subsingleton.elim _ _))
    have a : 2 ≤ dist v (0:V) := h.2 hv L.zero_mem y
    simp only [p,sub_self,add_zero]
    rw [dist_zero_right] at a
    nlinarith
  rw [e,physical _ q,Nat.cast_one]

theorem criterion (L : Submodule ℤ V) (h : between L) :
    density (L:Set V) ≤ optimum ↔ 16 ≤ ZLattice.covolume L volume := by
  obtain ⟨d,z⟩ := lattice_structure L h
  have e := ZLattice.covolume_pos L volume
  rw [one_cell L h,optimum_eq,mul_le_mul_iff_left₀ unit_pos,
    div_le_div_iff₀ e (by norm_num)]
  simp

def codeLattice := AddSubgroup.toIntSubmodule attainingLattice

theorem between_code : between codeLattice := by
  exact ⟨lattice_witness.1,lattice_witness.2.1⟩

theorem cell_witness : ZLattice.covolume codeLattice volume=16 := by
  have e : density (codeLattice:Set V)=optimum := lattice_witness.2.2
  rw [one_cell codeLattice between_code,optimum_eq] at e
  have q := mul_right_cancel₀ unit_pos.ne' e
  simp only [one_div,inv_inj] at q
  exact q

#print axioms PhaseSix.lattice_structure
#print axioms PhaseSix.one_cell
#print axioms PhaseSix.criterion
#print axioms PhaseSix.between_code
#print axioms PhaseSix.cell_witness
