import BallWindow
import FrameData

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open MeasureTheory Module ZSpan
open scoped Real

def side : ℝ := Real.sqrt 6
theorem side_pos : 0 < side := by unfold side;positivity
theorem side_square : side^2=6 := Real.sq_sqrt (by norm_num)

def cube : Matrix Pos Pos ℝ := Matrix.diagonal (fun _ => side)
def edge (j : Pos) : V := WithLp.toLp 2 (cube.col j)
def periods := Submodule.span ℤ (Set.range edge)

theorem cube_det : cube.det=6^8 := by
  rw [cube,Matrix.det_diagonal,prod_const,card_univ,Fintype.card_fin]
  change side^(2*8) = _
  rw [pow_mul,side_square]

theorem edge_basis : ∃ b : Basis Pos ℝ V, ⇑b=edge := by
  have h : IsUnit cube := cube.isUnit_iff_isUnit_det.mpr (by rw [cube_det];norm_num)
  have u : LinearIndependent ℝ edge :=
    (Matrix.linearIndependent_cols_of_isUnit h).map'
      (WithLp.linearEquiv 2 ℝ (Pos → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank u (by simp [Pos,V,Space]),?_⟩
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

theorem period_cell :
    ∃ (dc : DiscreteTopology periods) (_ : @IsZLattice ℝ _ (E:=V) _ _ periods dc),
    ZLattice.covolume periods volume=6^8 := by
  obtain ⟨b,hb⟩ := edge_basis
  unfold periods
  rw [←hb]
  let L := Submodule.span ℤ (Set.range b)
  refine ⟨inferInstance,inferInstance,?_⟩
  let e := EuclideanSpace.basisFun Pos ℝ
  have hvol : volume.real (fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, e.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  have Q : e.toBasis.toMatrix (Subtype.val ∘ b.restrictScalars ℤ) = cube := by
    ext i j
    rw [Basis.toMatrix_apply,Function.comp_apply,Basis.restrictScalars_apply,hb]
    exact e.coe_toBasis_repr_apply _ _
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume (b.restrictScalars ℤ) e.toBasis,
      hvol,mul_one,Basis.det_apply,Q,cube_det]
  norm_num

def period (z : Vec) : V := ∑ i, z i • edge i

theorem period_mem (v : V) : v ∈ periods ↔ ∃ z, period z=v := by
  exact Submodule.mem_span_range_iff_exists_fun ℤ

theorem edge_at (i j : Pos) : edge j i = if i=j then side else 0 := by
  change cube i j=_
  simp [cube,Matrix.diagonal_apply]

theorem period_at (z : Vec) (i : Pos) : period z i = side*(z i:ℝ) := by
  rw [period,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [WithLp.ofLp_smul,Pi.smul_apply,edge_at,zsmul_eq_mul,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,ite_true,mul_comm]

def offset (x : Site) : V := WithLp.toLp 2 fun i => ((x i).val:ℝ)/side

def gridPacking (A : Finset Site) : Set V := {v | ∃ x ∈ A, v-offset x ∈ periods}

theorem physical_scale (n : Vec) (x y : Site) :
    6*‖period n + (offset x - offset y)‖^2 =
      ∑ i, (6*(n i:ℝ)+(x i).val-(y i).val)^2 := by
  rw [PiLp.norm_sq_eq_of_L2,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  change 6*(period n i + (((x i).val:ℝ)/side - ((y i).val:ℝ)/side))^2=_
  rw [period_at,← side_square,← mul_pow]
  congr 1
  rw [mul_add,←mul_assoc,←sq,mul_sub,mul_div_cancel₀ _ side_pos.ne',mul_div_cancel₀ _ side_pos.ne']
  ring

#print axioms PhaseSix.side_pos
#print axioms PhaseSix.side_square
#print axioms PhaseSix.cube_det
#print axioms PhaseSix.edge_basis
#print axioms PhaseSix.period_cell
#print axioms PhaseSix.period_mem
#print axioms PhaseSix.edge_at
#print axioms PhaseSix.period_at
#print axioms PhaseSix.physical_scale
