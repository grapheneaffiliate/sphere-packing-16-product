import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open MeasureTheory Module Metric Filter Topology
open scoped Real ENNReal
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V := Space 16

def Separate {m : ℕ} (L : Submodule ℤ V) (p : Fin m → V) : Prop :=
  ∀ i j, ∀ x ∈ L, i ≠ j ∨ x ≠ 0 → 4 ≤ ‖x+(p i-p j)‖^2

def centers {m : ℕ} (L : Submodule ℤ V) (p : Fin m → V) : Set V :=
  {x | ∃ i, x-p i ∈ L}
def unitVol := volume.real (ball (0:V) 1)
theorem unit_formula : unitVol = π^8 / (Nat.factorial 8:ℝ) := by
  rw [unitVol,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 8)
    (by simp [V,Space])]
  simp [ENNReal.toReal_ofReal (show 0 ≤ π^8 / (Nat.factorial 8:ℝ) by positivity)]

theorem unit_pos : 0 < unitVol := by rw [unit_formula];positivity

theorem real_ball (R : ℝ) (hr : 0 ≤ R) :
    volume.real (ball (0:V) R) = R^16 * unitVol := by
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,Measure.addHaar_real_closedBall _ _ hr,
      show finrank ℝ V = 16 by simp [V,Space]]
  rfl

variable (L : Submodule ℤ V) [DiscreteTopology L]
def nodes (R : ℝ) := closedBall (0:V) R ∩ (L:Set V)
theorem finite_nodes (R : ℝ) : (nodes L R).Finite := by
  have hc : IsClosed (L : Set V) := by
    let _ : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    simpa [Submodule.coe_toAddSubgroup] using! (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    isBounded_closedBall hc

theorem asymptotic [IsZLattice ℝ L] :
    Tendsto (fun R : ℝ => ((nodes L R).ncard:ℝ) / R^16) atTop
      (𝓝 (unitVol / ZLattice.covolume L volume)) := by
  let f := fun x : V => ‖x‖^16
  have eq (r : ℝ) (hr : 0 ≤ r) :
      {x ∈ (Set.univ : Set V) | f x ≤ r^16} = closedBall (0:V) r := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_univ,true_and,f,mem_closedBall,dist_zero_right]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hr (by decide)
  have eq1 := eq 1 zero_le_one
  rw [one_pow] at eq1
  have h := ZLattice.covolume.tendsto_card_le_div' L (F := f) (X := Set.univ)
    (fun _ _ _ _ => Set.mem_univ _)
    (by
      intro x r hr
      rw [show finrank ℝ V = 16 by simp [V,Space]]
      dsimp only [f]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_pow])
    (by rw [eq1];exact isBounded_closedBall)
    (by rw [eq1];exact measurableSet_closedBall)
    (by rw [eq1,frontier_closedBall _ one_ne_zero];exact Measure.addHaar_sphere _ _ _)
  rw [eq1,Measure.addHaar_real_closedBall_eq_addHaar_real_ball] at h
  refine (h.comp (tendsto_pow_atTop (α := ℝ) (by decide : (16:ℕ) ≠ 0))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,eq r hr,Nat.card_coe_set_eq,nodes]

theorem translated [IsZLattice ℝ L] (m : ℕ) (b : ℝ) :
    Tendsto (fun R : ℝ => (m:ℝ)*((nodes L (R+b)).ncard:ℝ) / volume.real (ball (0:V) R))
       atTop (𝓝 ((m:ℝ)/ZLattice.covolume L volume)) := by
  have h := (asymptotic L).comp (tendsto_atTop_add_const_right atTop b tendsto_id)
  have hb : Tendsto (fun R : ℝ => b/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht := (tendsto_const_nhds (x := (1:ℝ)) |>.add hb).pow 16
  have hv := ((h.mul ht).const_mul (m:ℝ)).div_const unitVol
  have hp := unit_pos
  have he : (m:ℝ)*(unitVol / ZLattice.covolume L volume * (1+0)^16)/unitVol =
      (m:ℝ) / ZLattice.covolume L volume := by field_simp; ring
  rw [he] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-b))] with r hr
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
  have hr1 : 0 < r+b := by linarith [(le_max_right _ _).trans_lt hr]
  simp only [Function.comp_apply,id_eq,real_ball r hr0.le]
  field_simp

#print axioms PhaseSix.unit_formula
#print axioms PhaseSix.unit_pos
#print axioms PhaseSix.real_ball
#print axioms PhaseSix.finite_nodes
#print axioms PhaseSix.asymptotic
#print axioms PhaseSix.translated
