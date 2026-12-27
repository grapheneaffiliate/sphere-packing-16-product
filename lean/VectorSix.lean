import FrameData

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

theorem norm_spin (x : Vec) : normSq (spin x)=24*normSq x := by
  simp only [normSq,spin,pow_two,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have t : ∀ k : Pos, (∑ j, x i * B i j * (x k * B k j)) =
      x i*x k * (if i=k then 24 else 0) := by
    intro k
    rw [←gramB,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp only [t,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

theorem check_zero : Checks (fun _ => 0) := by simp [Checks]

theorem check_linear {s : Finset I} {x : I → Vec} (h : ∀ i, Checks (x i)) (a : I → ℤ) :
    Checks (fun j => ∑ i ∈ s, a i * x i j) := by
  refine ⟨fun j => ⟨?_,?_⟩,?_,fun k => ?_⟩
  · exact dvd_sum fun i _ => dvd_mul_of_dvd_right ((h i).1 j).1 _
  · rw [← sum_sub_distrib]
    simp only [← mul_sub]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right ((h i).1 j).2 _
  · rw [sum_comm]
    simp only [←mul_sum]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (h i).2.1 _
  · simp only [mul_sum]
    rw [sum_comm]
    refine dvd_sum fun i _ => ?_
    convert dvd_mul_of_dvd_right ((h i).2.2 k) (a i) using 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring

theorem check_plus {x y : Vec} (h : Checks x) (u : Checks y) :
    Checks (fun i => x i+y i) := by
  refine ⟨fun i => ⟨dvd_add ((h.1 i).1) ((u.1 i).1),?_⟩,?_,fun k => ?_⟩
  · rw [show x i+y i-(x 0+y 0)=(x i-x 0)+(y i-y 0) by ring]
    exact dvd_add (h.1 i).2 (u.1 i).2
  · rw [sum_add_distrib]
    exact dvd_add h.2.1 u.2.1
  · simp only [mul_add,sum_add_distrib]
    exact dvd_add (h.2.2 k) (u.2.2 k)

theorem check_sub {x y : Vec} (h : Checks x) (u : Checks y) :
    Checks (fun i => x i-y i) := by
  refine ⟨fun i => ⟨dvd_sub ((h.1 i).1) ((u.1 i).1),?_⟩,?_,fun k => ?_⟩
  · rw [show x i-y i-(x 0-y 0)=(x i-x 0)-(y i-y 0) by ring]
    exact dvd_sub (h.1 i).2 (u.1 i).2
  · rw [sum_sub_distrib]
    exact dvd_sub h.2.1 u.2.1
  · simp only [mul_sub,sum_sub_distrib]
    exact dvd_sub (h.2.2 k) (u.2.2 k)

theorem spin_add {x y : Vec} (h : Checks (spin x)) (u : Checks (spin y)) :
    Checks (spin (fun j => x j + y j)) := by
  convert check_plus h u using 1
  funext i
  simp only [spin,add_mul,sum_add_distrib]

theorem spin_sub {x y : Vec} (h : Checks (spin x)) (u : Checks (spin y)) :
    Checks (spin (fun j => x j - y j)) := by
  convert check_sub h u using 1
  funext i
  simp only [spin,sub_mul,sum_sub_distrib]

theorem spin_sum [Fintype I] {x : I → Vec} (h : ∀ i, Checks (spin (x i))) (a : I → ℤ) :
    Checks (spin (fun j => ∑ i, a i * x i j)) := by
  convert check_linear (s:=univ) h a using 1
  funext j
  simp only [spin,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem spin_mod {x y : Vec} (h : Checks (spin x)) (e : ∀ i, 6 ∣ y i-x i) :
    Checks (spin y) := by
  choose u hu using e
  have z := check_linear (s:=univ) six_check u
  convert check_plus h z using 1
  funext j
  simp only [spin,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show y i=x i+6*u i by linarith only [hu i]]
  ring

#print axioms PhaseSix.norm_spin
#print axioms PhaseSix.check_zero
#print axioms PhaseSix.check_linear
#print axioms PhaseSix.check_plus
#print axioms PhaseSix.check_sub
#print axioms PhaseSix.spin_add
#print axioms PhaseSix.spin_sub
#print axioms PhaseSix.spin_sum
#print axioms PhaseSix.spin_mod
