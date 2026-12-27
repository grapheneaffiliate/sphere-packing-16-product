import BallWindow

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}
open MeasureTheory Metric Filter Topology
open scoped ENNReal

variable {m : ℕ} {L : Submodule ℤ V} (p : Fin m → V)
def sample (L : Submodule ℤ V) (R : ℝ) : Set V :=
  (fun z : Fin m × V => z.2+p z.1) '' ((Set.univ : Set (Fin m)) ×ˢ nodes L R)

theorem sample_finite (L : Submodule ℤ V) [DiscreteTopology L] (R : ℝ) :
    (sample p L R).Finite :=
  ((Set.finite_univ).prod (finite_nodes L R)).image _

theorem sample_size (hs : Separate L p) (R : ℝ) :
    (sample p L R).ncard = m * (nodes L R).ncard := by
  have hinj : Set.InjOn (fun z : Fin m × V => z.2+p z.1)
      ((Set.univ : Set (Fin m)) ×ˢ nodes L R) := by
    rintro ⟨i,x⟩ ⟨_,_,hx⟩ ⟨j,y⟩ ⟨_,_,hy⟩ h
    change x+p i = y+p j at h
    by_cases he : i=j
    · subst j
      rw [add_right_cancel h]
    have he' := hs i j (x-y) (L.sub_mem hx hy) (.inl he)
    rw [show x-y+(p i-p j) = 0 by rw [show x-y+(p i-p j) = (x+p i)-(y+p j) by abel,h,sub_self]] at he'
    norm_num at he'
  rw [sample,hinj.ncard_image,Set.ncard_prod,Set.ncard_univ]
  simp

theorem packing (hs : Separate L p) :
    (centers L p).Pairwise (fun x y => 2 ≤ dist x y) := by
  rintro x ⟨i,hi⟩ y ⟨j,hj⟩ hne
  have hh : i ≠ j ∨ (x - p i) - (y - p j) ≠ 0 := by
    by_cases e : i=j
    · subst j
      exact .inr (sub_ne_zero.mpr (fun h => hne (sub_left_inj.mp h)))
    exact .inl e
  have he := hs i j _ (L.sub_mem hi hj) hh
  rw [show x - p i - (y - p j) + (p i - p j) = x-y by abel,← dist_eq_norm] at he
  change 2 ≤ dist x y
  nlinarith [dist_nonneg (x:=x) (y:=y)]

theorem bounds (L : Submodule ℤ V) (b : ℝ) (h : ∀ i, ‖p i‖ < b) (R : ℝ) :
    sample p L (R + -b) ⊆ centers L p ∩ ball 0 R ∧
    centers L p ∩ ball 0 R ⊆ sample p L (R+b) := by
  constructor
  · rintro _ ⟨⟨i,x⟩,⟨_,hx,hL⟩,rfl⟩
    change dist x 0 ≤ R + -b at hx
    rw [dist_zero_right] at hx
    refine ⟨⟨i,?_⟩,?_⟩
    · change x+p i-p i ∈ L
      rwa [add_sub_cancel_right]
    · change x+p i ∈ ball 0 R
      rw [mem_ball,dist_zero_right]
      linarith [norm_add_le x (p i),h i]
  · rintro x ⟨⟨i,hi⟩,hx⟩
    rw [mem_ball,dist_zero_right] at hx
    refine ⟨⟨i,x-p i⟩,⟨Set.mem_univ _,?_,hi⟩,sub_add_cancel x (p i)⟩
    change dist (x-p i) 0 ≤ R+b
    rw [dist_zero_right]
    linarith [norm_sub_le x (p i),h i]

theorem window_card [DiscreteTopology L] [IsZLattice ℝ L] (hs : Separate L p) :
    Tendsto (fun R : ℝ => ((centers L p ∩ ball 0 R).ncard:ℝ) / volume.real (ball (0:V) R))
      atTop (𝓝 ((m:ℝ)/ZLattice.covolume L volume)) := by
  obtain ⟨t,ht⟩ := (Set.finite_range fun i => ‖p i‖).bddAbove
  let b := t+1
  have hb (i) : ‖p i‖ < b := (ht (Set.mem_range_self i)).trans_lt (lt_add_one _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (translated L m (-b)) (translated L m b)
  · filter_upwards with R
    obtain ⟨hl,hu⟩ := bounds p L b hb R
    have le := Set.ncard_le_ncard hl ((sample_finite p L _).subset hu)
    rw [sample_size p hs] at le
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) measureReal_nonneg
  · filter_upwards with R
    have le := Set.ncard_le_ncard (bounds p L b hb R).2 (sample_finite p L _)
    rw [sample_size p hs] at le
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) measureReal_nonneg

def number (S : Set V) : ℝ≥0∞ :=
  limsup (fun R : ℝ => (↑(S ∩ ball 0 R).encard : ℝ≥0∞) /
      volume (ball (0 : V) R)) atTop

theorem count_exact [DiscreteTopology L] [IsZLattice ℝ L] (hs : Separate L p) :
    number (centers L p) = ENNReal.ofReal ((m:ℝ)/ZLattice.covolume L volume) := by
  apply Tendsto.limsup_eq
  refine (ENNReal.tendsto_ofReal (window_card p hs)).congr' ?_
  obtain ⟨t,ht⟩ := (Set.finite_range fun i => ‖p i‖).bddAbove
  have hb (i) : ‖p i‖ < t+1 := (ht (Set.mem_range_self i)).trans_lt (lt_add_one _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  have hf := (sample_finite p L _).subset (bounds p L (t+1) hb R).2
  have hp : 0 < volume.real (ball (0:V) R) := by
    rw [real_ball _ hr.le]
    exact mul_pos (pow_pos hr _) unit_pos
  rw [ENNReal.ofReal_div_of_pos hp,measureReal_def,ENNReal.ofReal_toReal measure_ball_ne_top,
      ←hf.cast_ncard_eq]
  simp

#print axioms PhaseSix.sample_finite
#print axioms PhaseSix.sample_size
#print axioms PhaseSix.packing
#print axioms PhaseSix.bounds
#print axioms PhaseSix.window_card
#print axioms PhaseSix.count_exact
