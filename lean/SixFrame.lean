import ProductMaximum

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

theorem rotate (f : V ≃ₗᵢ[ℝ] V) (S : Set V) :
    density (f '' S) = density S := by
  have e : fraction (f '' S)=fraction S := by
    funext r
    have m : f ⁻¹' part (f '' S) r = part S r := by
      ext x
      simp only [Set.mem_preimage,part,Set.mem_inter_iff,covers,mem_ball,dist_zero_right,
        f.norm_map]
      refine and_congr ?_ Iff.rfl
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
        exact ⟨y,hy,by simpa using h⟩
      · rintro ⟨y,hy,h⟩
        exact ⟨f y,Set.mem_image_of_mem _ hy,by simpa using h⟩
    have q := f.measurePreserving.measure_preimage_emb f.toHomeomorph.measurableEmbedding
      (part (f '' S) r)
    rw [m] at q
    rw [fraction,fraction,measureReal_def,←q]
    rfl
  rw [density,density,e]

theorem ortho_basis (v : Pos → V)
    (gram : ∀ i j, ⟪v i,v j⟫ = if i=j then (6:ℝ) else 0) :
    ∃ b : OrthonormalBasis Pos ℝ V, ∀ i, side • b i=v i := by
  let u := fun i => side⁻¹ • v i
  have h : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [u,inner_smul_left,inner_smul_right,RCLike.conj_to_real,gram]
    split
    · field_simp
      norm_num [side_square]
    · ring
  have e : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    rw [h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [V,Space])]
  refine ⟨OrthonormalBasis.mk h e,fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact smul_inv_smul₀ side_pos.ne' (v i)

theorem mapped_frame (L : AddSubgroup V) (b : OrthonormalBasis Pos ℝ V)
    (inside : ∀ i, side • b i ∈ L)
    (integer : ∀ x ∈ L, ∀ i, ∃ k : ℤ, ⟪side • b i,x⟫=(k:ℝ)) :
    bracket (L.map b.repr.toLinearEquiv.toAddMonoidHom) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ i
    change ∃ k : ℤ, side * b.repr x i=(k:ℝ)
    rw [b.repr_apply_apply]
    simpa only [inner_smul_left,RCLike.conj_to_real] using integer x hx i
  · intro x hx
    refine AddSubgroup.mem_map.mpr ⟨b.repr.symm x,?_,b.repr.apply_symm_apply x⟩
    rw [←b.sum_repr_symm]
    refine L.sum_mem fun i _ => ?_
    obtain ⟨k,hk⟩ := (periods_iff _).mp hx i
    have t := L.zsmul_mem (inside i) k
    rw [hk,mul_comm,mul_smul]
    simpa only [Int.cast_smul_eq_zsmul] using t

/-- An orthogonal 6-frame in the group, plus integrality just against the frame, suffices. -/
theorem six_frame (L : AddSubgroup V) (v : Pos → V)
    (d : spaced (L:Set V))
    (inside : ∀ i, v i ∈ L)
    (gram : ∀ i j, ⟪v i,v j⟫ = if i=j then (6:ℝ) else 0)
    (integer : ∀ x ∈ L, ∀ i, ∃ k : ℤ, ⟪v i,x⟫=(k:ℝ)) :
    density (L:Set V) ≤ π^8 / (16 * (Nat.factorial 8 : ℝ)) := by
  obtain ⟨b,e⟩ := ortho_basis v gram
  have h := mapped_frame L b (by simpa only [e]) (by simpa only [e])
  rw [←rotate b.repr (L:Set V)]
  apply lattice_upper _ h
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
  change 2 ≤ dist (b.repr x) (b.repr y)
  rw [b.repr.isometry.dist_eq]
  exact d hx hy (fun he => ne (by rw [he]))

theorem integral_frame (L : AddSubgroup V) (v : Pos → V)
    (minsq : ∀ x ∈ L, x≠0 → 4 ≤ ‖x‖^2)
    (integral : ∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, ⟪x,y⟫=(k:ℝ))
    (inside : ∀ i, v i ∈ L)
    (gram : ∀ i j, ⟪v i,v j⟫ = if i=j then (6:ℝ) else 0) :
    density (L:Set V) ≤ π^8 / (16 * (Nat.factorial 8 : ℝ)) := by
  apply six_frame L v _ inside gram (fun x hx i => integral _ (inside i) x hx)
  intro x hx y hy ne
  have e := minsq _ (L.sub_mem hx hy) (sub_ne_zero.mpr ne)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x-y)]

#print axioms PhaseSix.rotate
#print axioms PhaseSix.ortho_basis
#print axioms PhaseSix.mapped_frame
#print axioms PhaseSix.six_frame
#print axioms PhaseSix.integral_frame
