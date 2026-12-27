import SixFrame

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open MeasureTheory
open scoped Real RealInnerProductSpace

theorem even_word (w : Site) (h : w ∈ code) : (12:ℤ) ∣ (distance w 0:ℤ) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨z,_,e⟩ := mem_image.mp code_zero
  rw [←e,←distance_sq]
  exact (valid_square (lifted_ok x z)).1

theorem even_norm {x : V} (h : x ∈ attainingLattice) :
    ∃ k : ℤ, ‖x‖^2=2*(k:ℝ) := by
  change x ∈ (attainingLattice:Set V) at h
  rw [explicit_set] at h
  obtain ⟨w,hw,hx⟩ := h
  obtain ⟨n,en⟩ := (period_mem _).mp hx
  have a := expanded_eq n w 0
  rw [offset_zero,sub_zero,en,sub_add_cancel] at a
  have b := (expanded_min n w 0).2
  have c := even_word w hw
  have g : (12:ℤ) ∣ expanded n w 0 := by omega
  obtain ⟨k,ek⟩ := g
  rw [ek] at a
  push_cast at a
  exact ⟨k,by linarith⟩

theorem integer_code {x y : V} (h : x ∈ attainingLattice) (g : y ∈ attainingLattice) :
    ∃ k : ℤ, ⟪x,y⟫=(k:ℝ) := by
  obtain ⟨l,hl⟩ := even_norm h
  obtain ⟨m,hm⟩ := even_norm g
  obtain ⟨n,hn⟩ := even_norm (attainingLattice.sub_mem h g)
  refine ⟨l+m-n,?_⟩
  rw [norm_sub_sq_real,hl,hm] at hn
  push_cast
  linarith

theorem gram_edge (i j : Pos) : ⟪edge i,edge j⟫ = if i=j then (6:ℝ) else 0 := by
  rw [PiLp.inner_apply, sum_eq_single i]
  · simp only [edge_at,ite_true]
    split
    · rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,side_square]
    · simp
  · intro k _ ne
    rw [edge_at,ite_eq_right ne,inner_zero_left]
  · simp

def FramedIntegral (L : AddSubgroup V) : Prop :=
  (∀ x ∈ L, x≠0 → 4 ≤ ‖x‖^2) ∧
  (∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, ⟪x,y⟫=(k:ℝ)) ∧
  ∃ v : Pos → V, (∀ i, v i ∈ L) ∧ ∀ i j, ⟪v i,v j⟫ = if i=j then (6:ℝ) else 0

theorem integral_example : FramedIntegral attainingLattice := by
  refine ⟨?_,fun _ hx _ hy => integer_code hx hy,edge,?_,gram_edge⟩
  · intro x hx ne
    have e : 2 ≤ dist x (0:V) := lattice_witness.2.1 hx attainingLattice.zero_mem ne
    rw [dist_zero_right] at e
    nlinarith
  · intro i
    exact lattice_witness.1.2 _ (Submodule.subset_span (Set.mem_range_self i))

theorem framed_maximum :
    IsGreatest ((fun L : AddSubgroup V => density (L:Set V)) '' {L | FramedIntegral L})
      (π^8 / (16 * (Nat.factorial 8 : ℝ))) := by
  refine ⟨⟨attainingLattice,integral_example,lattice_witness.2.2⟩,?_⟩
  rintro _ ⟨L,⟨m,a,v,i,g⟩,rfl⟩
  exact integral_frame L v m a i g

#print axioms PhaseSix.even_word
#print axioms PhaseSix.even_norm
#print axioms PhaseSix.integer_code
#print axioms PhaseSix.gram_edge
#print axioms PhaseSix.integral_example
#print axioms PhaseSix.framed_maximum
