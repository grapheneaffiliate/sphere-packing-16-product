import VolumeCover

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}
open MeasureTheory Metric Filter Topology

variable {m : ℕ} {L : Submodule ℤ V} (p : Fin m → V)

theorem sample_sub (L : Submodule ℤ V) (r : ℝ) :
    sample p L r ⊆ centers L p := by
  rintro _ ⟨⟨i,x⟩,⟨_,_,h⟩,rfl⟩
  exact ⟨i,by change x+p i-p i ∈ L; rwa [add_sub_cancel_right]⟩

theorem enclosure (L : Submodule ℤ V) (b : ℝ) (h : ∀ i, ‖p i‖ < b) (r : ℝ) :
    cover (sample p L (r+(-1-b))) ⊆ part (centers L p) r ∧
    part (centers L p) r ⊆ cover (sample p L (r+(1+b))) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,hd⟩ := covers.mp hx
    rw [show r+(-1-b) = (r-1)+ -b by ring] at hy
    obtain ⟨hc,hr⟩ := (bounds p L b h (r-1)).1 hy
    rw [mem_ball] at hr
    exact ⟨covers.mpr ⟨y,hc,hd⟩,mem_ball.mpr (by linarith [dist_triangle x y 0])⟩
  · rintro x ⟨hx,hr⟩
    obtain ⟨y,hy,hd⟩ := covers.mp hx
    rw [mem_ball] at hr
    refine covers.mpr ⟨y,?_,hd⟩
    rw [← add_assoc]
    apply (bounds p L b h (r+1)).2
    exact ⟨hy,mem_ball.mpr (by linarith [dist_triangle_left y 0 x,dist_comm x y])⟩

theorem sample_limit [DiscreteTopology L] [IsZLattice ℝ L] (hs : Separate L p) (c : ℝ) :
    Tendsto (fun r : ℝ => volume.real (cover (sample p L (r+c))) /
        volume.real (ball (0:V) r)) atTop
      (𝓝 ((m:ℝ)/ZLattice.covolume L volume * unitVol)) := by
  refine ((translated L m c).mul_const unitVol).congr' ?_
  filter_upwards with r
  rw [occupied (sample_finite p L _) ((packing p hs).mono (sample_sub p L _)),sample_size p hs]
  push_cast
  ring

theorem reaches [DiscreteTopology L] [IsZLattice ℝ L] (hs : Separate L p) :
    Tendsto (fraction (centers L p)) atTop (𝓝 ((m:ℝ)/ZLattice.covolume L volume * unitVol)) := by
  obtain ⟨t,ht⟩ := (Set.finite_range fun i => ‖p i‖).bddAbove
  let b := t+1
  have hb (i) : ‖p i‖ < b := (ht (Set.mem_range_self i)).trans_lt (lt_add_one _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (sample_limit p hs (-1-b)) (sample_limit p hs (1+b))
  · filter_upwards with r
    exact div_le_div_of_nonneg_right
      (measureReal_mono (enclosure p L b hb r).1 (bounded_part _ _)) measureReal_nonneg
  · filter_upwards with r
    exact div_le_div_of_nonneg_right
      (measureReal_mono (enclosure p L b hb r).2 (finite_cover (sample_finite p L _)))
      measureReal_nonneg

theorem physical [DiscreteTopology L] [IsZLattice ℝ L] (hs : Separate L p) :
    density (centers L p) = (m:ℝ)/ZLattice.covolume L volume * unitVol :=
  (reaches p hs).limsup_eq

#print axioms PhaseSix.sample_sub
#print axioms PhaseSix.enclosure
#print axioms PhaseSix.sample_limit
#print axioms PhaseSix.reaches
#print axioms PhaseSix.physical
