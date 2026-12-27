import CountMotif

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}
open MeasureTheory Metric Filter Topology
open scoped Real ENNReal

def cover (S : Set V) : Set V := ⋃ x : S, closedBall (x:V) 1

theorem covers {S : Set V} {x : V} :
    x ∈ cover S ↔ ∃ y ∈ S, dist x y ≤ 1 := by
  simp [cover,mem_closedBall]

theorem finite_cover {S : Set V} (hf : S.Finite) : volume (cover S) ≠ ⊤ := by
  let _ := hf.fintype
  exact (isCompact_iUnion (fun i : S => isCompact_closedBall (i:V) 1)).measure_lt_top.ne

theorem occupied {S : Set V} (hf : S.Finite) (hp : S.Pairwise (fun x y => 2 ≤ dist x y)) :
    volume.real (cover S) = (S.ncard : ℝ)*unitVol := by
  let _ := hf.fintype
  have hc : Fintype.card S = S.ncard := by rw [← Nat.card_eq_fintype_card];rfl
  apply le_antisymm
  · refine le_trans (measureReal_iUnion_fintype_le (μ := volume)
      (fun i : S => closedBall (i:V) 1)) ?_
    simp only [Measure.addHaar_real_closedBall_eq_addHaar_real_ball,Measure.addHaar_real_ball_center,
      Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
    exact le_rfl
  · have ho : (⋃ i : S, ball (i:V) 1) ⊆ cover S := by
      exact Set.iUnion_mono (fun i => ball_subset_closedBall)
    refine le_trans ?_ (measureReal_mono ho (finite_cover hf))
    have hd : Pairwise (Function.onFun Disjoint (fun i : S => ball (i:V) 1)) := by
      intro i j hij
      change Disjoint (ball (i:V) 1) (ball (j:V) 1)
      rw [Set.disjoint_left]
      intro x hi hj
      have hh := hp i.property j.property (fun he => hij (Subtype.ext he))
      change 2 ≤ dist (i:V) (j:V) at hh
      rw [mem_ball,dist_comm] at hi
      rw [mem_ball] at hj
      linarith [dist_triangle (i:V) x (j:V)]
    rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_ball) (fun _ => measure_ball_ne_top)]
    simp only [Measure.addHaar_real_ball_center,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
    exact le_rfl

def part (S : Set V) (r : ℝ) := cover S ∩ ball (0 : V) r
def fraction (S : Set V) (r : ℝ) := volume.real (part S r) / volume.real (ball (0:V) r)
def density (S : Set V) : ℝ := limsup (fraction S) atTop

theorem bounded_part (S : Set V) (r : ℝ) : volume (part S r) ≠ ⊤ :=
  ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne

theorem density_mono {S T : Set V} (hs : S ⊆ T) : density S ≤ density T := by
  apply limsup_le_limsup
  · filter_upwards with r
    apply div_le_div_of_nonneg_right _ measureReal_nonneg
    apply measureReal_mono _ (bounded_part T r)
    rintro x ⟨hx,hr⟩
    obtain ⟨y,hy,hd⟩ := covers.mp hx
    exact ⟨covers.mpr ⟨y,hs hy,hd⟩,hr⟩
  · refine isCoboundedUnder_le_of_eventually_le atTop (x := (0:ℝ)) ?_
    filter_upwards with r
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  · refine ⟨1, ?_⟩
    change ∀ᶠ r in atTop, fraction T r ≤ 1
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hv : 0 < volume.real (ball (0:V) r) := by
      rw [real_ball _ hr.le]
      exact mul_pos (pow_pos hr _) unit_pos
    exact (div_le_one hv).mpr (measureReal_mono Set.inter_subset_right measure_ball_ne_top)

#print axioms PhaseSix.covers
#print axioms PhaseSix.finite_cover
#print axioms PhaseSix.occupied
#print axioms PhaseSix.bounded_part
#print axioms PhaseSix.density_mono
