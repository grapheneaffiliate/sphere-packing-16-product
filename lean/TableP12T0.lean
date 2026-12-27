import ScanProduct

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

def qTableP12T0 : ProductPrice :=
  ⟨4096, 1,
    (fun k => match k with
      | 0 => 280
      | _ => 0),
    (fun k => match k with
      | 0 => -1
      | 1 => -1
      | 2 => -1
      | 3 => -1
      | 4 => -1
      | 5 => -1
      | 6 => -1
      | 7 => -1
      | 8 => -1
      | 9 => -1
      | 10 => -1
      | 11 => -1
      | 12 => -1
      | 13 => -1
      | 14 => -1
      | 15 => -1
      | 16 => -1
      | _ => 0),
    [],
    (fun k => match k with
      | 0 => [(225,255),
          (169,238),
          (121,221),
          (81,204),
          (49,187),
          (25,170),
          (9,153),
          (1,136),
          (1,119),
          (9,102),
          (25,85),
          (49,68),
          (81,51),
          (121,34),
          (169,17),
          (225,0)]
      | _ => []),
    (fun k => match k with
      | _ => [])⟩

theorem qTableP12T0_weights : checkWeight qTableP12T0=true := by decide +kernel

theorem qTableP12T0_block0 : checkBlock qTableP12T0 0=true := by decide +kernel

theorem qTableP12T0_block1 : checkBlock qTableP12T0 1=true := by decide +kernel

theorem qTableP12T0_block2 : checkBlock qTableP12T0 2=true := by decide +kernel

theorem qTableP12T0_block3 : checkBlock qTableP12T0 3=true := by decide +kernel

theorem qTableP12T0_block4 : checkBlock qTableP12T0 4=true := by decide +kernel

theorem qTableP12T0_block5 : checkBlock qTableP12T0 5=true := by decide +kernel

theorem qTableP12T0_block6 : checkBlock qTableP12T0 6=true := by decide +kernel

theorem qTableP12T0_block7 : checkBlock qTableP12T0 7=true := by decide +kernel

theorem qTableP12T0_block8 : checkBlock qTableP12T0 8=true := by decide +kernel

theorem qTableP12T0_block9 : checkBlock qTableP12T0 9=true := by decide +kernel

theorem qTableP12T0_block10 : checkBlock qTableP12T0 10=true := by decide +kernel

theorem qTableP12T0_block11 : checkBlock qTableP12T0 11=true := by decide +kernel

theorem qTableP12T0_block12 : checkBlock qTableP12T0 12=true := by decide +kernel

theorem qTableP12T0_block13 : checkBlock qTableP12T0 13=true := by decide +kernel

theorem qTableP12T0_block14 : checkBlock qTableP12T0 14=true := by decide +kernel

theorem qTableP12T0_block15 : checkBlock qTableP12T0 15=true := by decide +kernel

theorem qTableP12T0_block16 : checkBlock qTableP12T0 16=true := by decide +kernel

theorem qTableP12T0_all : negativeOn qTableP12T0 := by
  apply all_negative
  intro i hi
  interval_cases i
  · exact qTableP12T0_block0
  · exact qTableP12T0_block1
  · exact qTableP12T0_block2
  · exact qTableP12T0_block3
  · exact qTableP12T0_block4
  · exact qTableP12T0_block5
  · exact qTableP12T0_block6
  · exact qTableP12T0_block7
  · exact qTableP12T0_block8
  · exact qTableP12T0_block9
  · exact qTableP12T0_block10
  · exact qTableP12T0_block11
  · exact qTableP12T0_block12
  · exact qTableP12T0_block13
  · exact qTableP12T0_block14
  · exact qTableP12T0_block15
  · exact qTableP12T0_block16

theorem excludeTableP12T0 : forbidden 4096 1 :=
  rule_out qTableP12T0 (weight_ok _ qTableP12T0_weights) qTableP12T0_all (by decide +kernel) (by decide +kernel)

#print axioms PhaseSix.qTableP12T0_weights
#print axioms PhaseSix.qTableP12T0_block0
#print axioms PhaseSix.qTableP12T0_block1
#print axioms PhaseSix.qTableP12T0_block2
#print axioms PhaseSix.qTableP12T0_block3
#print axioms PhaseSix.qTableP12T0_block4
#print axioms PhaseSix.qTableP12T0_block5
#print axioms PhaseSix.qTableP12T0_block6
#print axioms PhaseSix.qTableP12T0_block7
#print axioms PhaseSix.qTableP12T0_block8
#print axioms PhaseSix.qTableP12T0_block9
#print axioms PhaseSix.qTableP12T0_block10
#print axioms PhaseSix.qTableP12T0_block11
#print axioms PhaseSix.qTableP12T0_block12
#print axioms PhaseSix.qTableP12T0_block13
#print axioms PhaseSix.qTableP12T0_block14
#print axioms PhaseSix.qTableP12T0_block15
#print axioms PhaseSix.qTableP12T0_block16
#print axioms PhaseSix.qTableP12T0_all
#print axioms PhaseSix.excludeTableP12T0
