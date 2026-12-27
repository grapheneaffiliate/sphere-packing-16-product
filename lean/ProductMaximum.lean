import SizeCases
import CellVolume
import TableP0T11
import TableP1T10
import TableP3T9
import TableP5T8
import TableP6T7
import TableP8T6
import TableP9T5
import TableP11T4
import TableP12T0

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open MeasureTheory
open scoped Real

theorem exclude_covered (U : Finset Bits) (C : Finset Trits) (h : Separates (crossCode U C)) :
    ¬covered U.card C.card := by
  intro t
  unfold covered at t
  rcases t with e|e|e|e|e|e|e|e|e
  · exact excludeTableP0T11 U C h e.1 e.2
  · exact excludeTableP1T10 U C h e.1 e.2
  · exact excludeTableP3T9 U C h e.1 e.2
  · exact excludeTableP5T8 U C h e.1 e.2
  · exact excludeTableP6T7 U C h e.1 e.2
  · exact excludeTableP8T6 U C h e.1 e.2
  · exact excludeTableP9T5 U C h e.1 e.2
  · exact excludeTableP11T4 U C h e.1 e.2
  · exact excludeTableP12T0 U C h e.1 e.2

theorem productBound (U : Finset Bits) (C : Finset Trits) (h : Separates (crossCode U C))
    {a b : ℕ} (hu : U.card=2^a) (hc : C.card=3^b) : U.card*C.card≤104976 :=
  (size_cases hu hc).resolve_right (exclude_covered U C h)

theorem any_product {A : Finset Site} (h : Separates A) (ha : HasProduct A) : A.card≤104976 := by
  obtain ⟨U,C,_,_,rfl,hu,hc⟩ := ha
  rw [cross_card]
  exact productBound U C h hu hc

theorem subgroup_bound (H : AddSubgroup Site) (h : Separates (wordsOf H)) :
    (wordsOf H).card ≤ 104976 :=
  any_product h (subgroup_product H)

theorem power_witness : HasProduct code := explicit_words ▸ subgroup_product optimalSubgroup

theorem product_cardinality :
    IsGreatest (Finset.card '' {A : Finset Site | HasProduct A ∧ Separates A}) 104976 := by
  refine ⟨⟨code,⟨power_witness,?_⟩,code_card⟩,?_⟩
  · exact (space_iff _).mp (grid_spacing code code_admitted)
  · rintro _ ⟨A,h,rfl⟩
    exact any_product h.2 h.1

/-- Maximum over all independent binary and ternary factors of prime-power cardinalities.
Neither factor has to be a linear code. -/
theorem product_density :
    IsGreatest (density '' {S : Set V | spaced S ∧ ∃ A, S=gridPacking A ∧ HasProduct A})
      (π^8 / (16 * (Nat.factorial 8 : ℝ))) := by
  refine ⟨⟨gridPacking code,⟨grid_spacing code code_admitted,code,rfl,power_witness⟩,
    physical_attained⟩,?_⟩
  rintro _ ⟨S,⟨d,A,rfl,h⟩,rfl⟩
  have t := (space_iff _).mp d
  exact card_to_density _ t (any_product t h)

/-- No further restrictions on distances besides separation. -/
theorem lattice_upper (L : AddSubgroup V) (h : bracket L) (d : spaced (L:Set V)) :
    density (L:Set V) ≤ optimum := by
  rw [lattice_words L h] at d ⊢
  have t := (space_iff _).mp d
  exact card_to_density _ t (subgroup_bound _ t)

theorem max_lattice_density :
    IsGreatest ((fun L : Submodule ℤ V => density (L:Set V)) '' {L | between L})
      (π^8 / (16 * (Nat.factorial 8 : ℝ))) := by
  refine ⟨⟨codeLattice,between_code,lattice_witness.2.2⟩,?_⟩
  rintro _ ⟨L,h,rfl⟩
  exact lattice_upper L.toAddSubgroup h.1 h.2

theorem min_lattice_covolume :
    IsLeast ((fun L : Submodule ℤ V => ZLattice.covolume L volume) '' {L | between L}) 16 := by
  refine ⟨⟨codeLattice,between_code,cell_witness⟩,?_⟩
  rintro _ ⟨L,h,rfl⟩
  exact (criterion L h).mp (lattice_upper L.toAddSubgroup h.1 h.2)

/-- Quantifier-expanded corollary for an arbitrary intermediate additive subgroup.
The family includes every integral lattice with a 6-frame after an orthogonal
change of coordinates. -/
theorem frame_bound (L : AddSubgroup V)
    (fine : ∀ x ∈ L, ∀ i, ∃ k : ℤ, Real.sqrt 6 * x i = (k:ℝ))
    (coarse : ∀ x : V, (∀ i, ∃ k : ℤ, x i = Real.sqrt 6 * (k:ℝ)) → x ∈ L)
    (le : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 2 ≤ dist x y) :
    density (L:Set V) ≤ π^8 / (16 * (Nat.factorial 8 : ℝ)) :=
  lattice_upper L ⟨fine,fun x hx => coarse x ((periods_iff _).mp hx)⟩
    (fun {x} hx {y} hy ne => le x hx y hy ne)

#print axioms PhaseSix.exclude_covered
#print axioms PhaseSix.productBound
#print axioms PhaseSix.any_product
#print axioms PhaseSix.subgroup_bound
#print axioms PhaseSix.power_witness
#print axioms PhaseSix.product_cardinality
#print axioms PhaseSix.product_density
#print axioms PhaseSix.lattice_upper
#print axioms PhaseSix.max_lattice_density
#print axioms PhaseSix.min_lattice_covolume
#print axioms PhaseSix.frame_bound
