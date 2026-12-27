import ScanProduct

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

def qTableP1T10 : ProductPrice :=
  ⟨2, 59049,
    (fun k => match k with
      | 0 => -590480000000001280
      | 6 => 9999999999813
      | 7 => 10000000000042
      | 8 => 10000000000141
      | 9 => 10000000000154
      | 10 => 10000000000091
      | 11 => 10000000000000
      | 12 => 9999999999885
      | 13 => 9999999999813
      | 14 => 9999999999849
      | 15 => 10000000000045
      | 16 => 10000000000442
      | _ => 0),
    (fun k => match k with
      | 0 => 20000000000000
      | _ => 0),
    [(12339743589734,4607),
          (7198183760686,4590),
          (3906250000001,4573),
          (1923076923077,4556),
          (822649572650,4539),
          (280448717949,4522),
          (60096153846,4505),
          (8012820513,4454),
          (6677350427,4437),
          (13354700855,4386),
          (1,577),
          (28044871795,4369),
          (1,272)],
    (fun k => match k with
      | _ => []),
    (fun k => match k with
      | 3 => [(19,255),
          (1,221),
          (1,253)]
      | 4 => [(4,238),
          (1,254),
          (3,269),
          (1,252)]
      | 5 => [(5,255),
          (2,268)]
      | 6 => [(1,270)]
      | 7 => [(1,221),
          (1,254),
          (1,269)]
      | 9 => [(1,153),
          (1,254)]
      | 10 => [(2,221),
          (2,204),
          (1,254)]
      | 11 => [(2,221)]
      | 14 => [(13,255),
          (1,238),
          (10,237)]
      | _ => [])⟩

theorem qTableP1T10_weights : checkWeight qTableP1T10=true := by decide +kernel

theorem qTableP1T10_block0 : checkBlock qTableP1T10 0=true := by decide +kernel

theorem qTableP1T10_block1 : checkBlock qTableP1T10 1=true := by decide +kernel

theorem qTableP1T10_block2 : checkBlock qTableP1T10 2=true := by decide +kernel

theorem qTableP1T10_block3 : checkBlock qTableP1T10 3=true := by decide +kernel

theorem qTableP1T10_block4 : checkBlock qTableP1T10 4=true := by decide +kernel

theorem qTableP1T10_block5 : checkBlock qTableP1T10 5=true := by decide +kernel

theorem qTableP1T10_block6 : checkBlock qTableP1T10 6=true := by decide +kernel

theorem qTableP1T10_block7 : checkBlock qTableP1T10 7=true := by decide +kernel

theorem qTableP1T10_block8 : checkBlock qTableP1T10 8=true := by decide +kernel

theorem qTableP1T10_block9 : checkBlock qTableP1T10 9=true := by decide +kernel

theorem qTableP1T10_block10 : checkBlock qTableP1T10 10=true := by decide +kernel

theorem qTableP1T10_block11 : checkBlock qTableP1T10 11=true := by decide +kernel

theorem qTableP1T10_block12 : checkBlock qTableP1T10 12=true := by decide +kernel

theorem qTableP1T10_block13 : checkBlock qTableP1T10 13=true := by decide +kernel

theorem qTableP1T10_block14 : checkBlock qTableP1T10 14=true := by decide +kernel

theorem qTableP1T10_block15 : checkBlock qTableP1T10 15=true := by decide +kernel

theorem qTableP1T10_block16 : checkBlock qTableP1T10 16=true := by decide +kernel

theorem qTableP1T10_all : negativeOn qTableP1T10 := by
  apply all_negative
  intro i hi
  interval_cases i
  · exact qTableP1T10_block0
  · exact qTableP1T10_block1
  · exact qTableP1T10_block2
  · exact qTableP1T10_block3
  · exact qTableP1T10_block4
  · exact qTableP1T10_block5
  · exact qTableP1T10_block6
  · exact qTableP1T10_block7
  · exact qTableP1T10_block8
  · exact qTableP1T10_block9
  · exact qTableP1T10_block10
  · exact qTableP1T10_block11
  · exact qTableP1T10_block12
  · exact qTableP1T10_block13
  · exact qTableP1T10_block14
  · exact qTableP1T10_block15
  · exact qTableP1T10_block16

theorem excludeTableP1T10 : forbidden 2 59049 :=
  rule_out qTableP1T10 (weight_ok _ qTableP1T10_weights) qTableP1T10_all (by decide +kernel) (by decide +kernel)

#print axioms PhaseSix.qTableP1T10_weights
#print axioms PhaseSix.qTableP1T10_block0
#print axioms PhaseSix.qTableP1T10_block1
#print axioms PhaseSix.qTableP1T10_block2
#print axioms PhaseSix.qTableP1T10_block3
#print axioms PhaseSix.qTableP1T10_block4
#print axioms PhaseSix.qTableP1T10_block5
#print axioms PhaseSix.qTableP1T10_block6
#print axioms PhaseSix.qTableP1T10_block7
#print axioms PhaseSix.qTableP1T10_block8
#print axioms PhaseSix.qTableP1T10_block9
#print axioms PhaseSix.qTableP1T10_block10
#print axioms PhaseSix.qTableP1T10_block11
#print axioms PhaseSix.qTableP1T10_block12
#print axioms PhaseSix.qTableP1T10_block13
#print axioms PhaseSix.qTableP1T10_block14
#print axioms PhaseSix.qTableP1T10_block15
#print axioms PhaseSix.qTableP1T10_block16
#print axioms PhaseSix.qTableP1T10_all
#print axioms PhaseSix.excludeTableP1T10
