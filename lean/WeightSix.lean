import VectorSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem even_pair (k : ℤ) : 2 ∣ k^2-k := by
  rcases show (2 ∣ k) ∨ (2 ∣ k-1) by omega with h|h
  · rw [show k^2-k=k*(k-1) by ring]
    exact dvd_mul_of_dvd_left h _
  · rw [show k^2-k=k*(k-1) by ring]
    exact dvd_mul_of_dvd_right h _

theorem twelve_point (a : ℤ) (h : 12 ∣ a) : 288 ∣ a^2-12*a := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨r,hr⟩ := even_pair k
  exact ⟨r, by linarith only [hr]⟩

theorem six_point (a : ℤ) (h : 12 ∣ a-6) : 288 ∣ a^2-36 := by
  obtain ⟨k,hk⟩ := h
  rw [show a=12*k+6 by omega]
  obtain ⟨r,hr⟩ := even_pair (-k)
  exact ⟨r,by linarith only [hr]⟩

theorem checks_cases {a : Vec} (h : Checks a) :
    (∀ i,12 ∣ a i) ∨ (∀ i,12 ∣ a i-6) := by
  have h0 := (h.1 0).1
  by_cases t : 12 ∣ a 0
  · left;intro i;have z := (h.1 i).2;omega
  · right;intro i;have z := (h.1 i).2;omega

theorem checks_mod {a : Vec} (h : Checks a) : 288 ∣ normSq a := by
  rcases checks_cases h with u|u
  · have t : 288 ∣ ∑ i, (a i^2-12*a i) := dvd_sum fun i _ => twelve_point _ (u i)
    rw [sum_sub_distrib,←mul_sum] at t
    have c := h.2.1
    unfold normSq
    omega
  · have t : 288 ∣ ∑ i, (a i^2-36) := dvd_sum fun i _ => six_point _ (u i)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin] at t
    change 288 ∣ normSq a - (576:ℤ) at t
    omega

theorem no_half_short {a : Vec} (h : ∀ i, 12 ∣ a i-6) : 576 ≤ normSq a := by
  calc
    (576:ℤ) = ∑ _ : Pos, (36:ℤ) := by simp [Pos]
    _ ≤ normSq a := by
      refine sum_le_sum fun i _ => ?_
      have t := h i
      rcases show a i ≤ -6 ∨ 6 ≤ a i by omega with z|z <;> nlinarith

theorem no_short {a : Vec} (h : Checks a) : normSq a ≠ 288 := by
  intro hs
  rcases checks_cases h with u|u
  case inr => have t := no_half_short u;omega
  have opt : ∀ i, a i=0 ∨ a i=12 ∨ a i= -12 := by
    intro i
    have p : a i^2 ≤ normSq a :=
      single_le_sum (f:=fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [hs] at p
    have z : -17 < a i ∧ a i < 17 := by constructor <;> nlinarith
    have t := u i
    omega
  let S := univ.filter (fun i => a i ≠ 0)
  have e : ∀ i ∈ S, a i=12 ∨ a i= -12 := fun i hi => (opt i).resolve_left (mem_filter.mp hi).2
  have outside : ∀ i, i ∉ S → a i=0 := by simp [S]
  have card : S.card=2 := by
    have two : normSq a=(S.card:ℤ)*144 := by
      calc
        _ = ∑ i ∈ S, a i^2 := by
          symm
          refine sum_subset (subset_univ _) (fun i _ hi => ?_)
          rw [outside i hi];norm_num
        _ = ∑ _ ∈ S, (144:ℤ) := by
          refine sum_congr rfl fun i hi => ?_
          rcases e i hi with d|d <;> rw [d] <;> norm_num
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    omega
  obtain ⟨i,j,ij,s⟩ := card_eq_two.mp card
  have l := e i (by rw [s];simp)
  have r := e j (by rw [s];simp)
  obtain ⟨k,bk⟩ := separates_bits i j ij
  have w : 24 ∣ ∑ t ∈ S, pick k t * a t := by
    rw [sum_subset (subset_univ _) (fun t _ ht => by rw [outside t ht,mul_zero])]
    exact h.2.2 k
  rw [s,sum_pair ij] at w
  rcases bk with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at w <;> simp only [one_mul,zero_mul,add_zero,zero_add] at w <;> omega

theorem valid_square {x : Vec} (h : Checks (spin x)) :
    12 ∣ normSq x ∧ normSq x ≠ 12 := by
  have u := checks_mod h
  have v := no_short h
  rw [norm_spin] at u v
  omega

#print axioms PhaseSix.even_pair
#print axioms PhaseSix.twelve_point
#print axioms PhaseSix.six_point
#print axioms PhaseSix.checks_cases
#print axioms PhaseSix.checks_mod
#print axioms PhaseSix.no_half_short
#print axioms PhaseSix.no_short
#print axioms PhaseSix.valid_square
