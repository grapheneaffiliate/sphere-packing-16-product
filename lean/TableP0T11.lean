import ScanProduct

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

def qTableP0T11 : ProductPrice :=
  ⟨1, 177147,
    (fun k => match k with
      | 0 => -80725741454548860928
      | 6 => -3966750000000216
      | 7 => -2358613636363763
      | 8 => -1466848484848548
      | 9 => -1296757575757631
      | 10 => -1369393939394000
      | 11 => -1270484848484900
      | 12 => -1300303030303084
      | 13 => -1266848484848537
      | 14 => -1818121212121289
      | 15 => -1291575757575812
      | _ => 0),
    (fun k => match k with
      | 0 => 2000000000000
      | 3 => 2000000000000
      | 4 => 2000000000000
      | 5 => 2000000000000
      | 6 => 2000000000000
      | 7 => 2000000000001
      | 8 => 2000000000001
      | 9 => 2000000000001
      | 10 => 2000000000001
      | 11 => -17393939393940
      | 12 => -122121212121217
      | 13 => -455696969696989
      | 14 => 1274181818181872
      | _ => 0),
    [(7291666666667,4623),
          (4176136363637,4622),
          (2215909090909,4621),
          (1060606060606,4620),
          (437500000000,4619),
          (142045454545,4618),
          (28409090909,4617),
          (1893939394,4614),
          (9469696970,4611),
          (28409090909,4610),
          (39772727273,4609)],
    (fun k => match k with
      | _ => []),
    (fun k => match k with
      | _ => [])⟩

theorem qTableP0T11_weights : checkWeight qTableP0T11=true := by decide +kernel

theorem qTableP0T11_block0 : checkBlock qTableP0T11 0=true := by decide +kernel

theorem qTableP0T11_block1 : checkBlock qTableP0T11 1=true := by decide +kernel

theorem qTableP0T11_block2 : checkBlock qTableP0T11 2=true := by decide +kernel

theorem qTableP0T11_block3 : checkBlock qTableP0T11 3=true := by decide +kernel

theorem qTableP0T11_block4 : checkBlock qTableP0T11 4=true := by decide +kernel

theorem qTableP0T11_block5 : checkBlock qTableP0T11 5=true := by decide +kernel

theorem qTableP0T11_block6 : checkBlock qTableP0T11 6=true := by decide +kernel

theorem qTableP0T11_block7 : checkBlock qTableP0T11 7=true := by decide +kernel

theorem qTableP0T11_block8 : checkBlock qTableP0T11 8=true := by decide +kernel

theorem qTableP0T11_block9 : checkBlock qTableP0T11 9=true := by decide +kernel

theorem qTableP0T11_block10 : checkBlock qTableP0T11 10=true := by decide +kernel

theorem qTableP0T11_block11 : checkBlock qTableP0T11 11=true := by decide +kernel

theorem qTableP0T11_block12 : checkBlock qTableP0T11 12=true := by decide +kernel

theorem qTableP0T11_block13 : checkBlock qTableP0T11 13=true := by decide +kernel

theorem qTableP0T11_block14 : checkBlock qTableP0T11 14=true := by decide +kernel

theorem qTableP0T11_block15 : checkBlock qTableP0T11 15=true := by decide +kernel

theorem qTableP0T11_block16 : checkBlock qTableP0T11 16=true := by decide +kernel

theorem qTableP0T11_all : negativeOn qTableP0T11 := by
  apply all_negative
  intro i hi
  interval_cases i
  · exact qTableP0T11_block0
  · exact qTableP0T11_block1
  · exact qTableP0T11_block2
  · exact qTableP0T11_block3
  · exact qTableP0T11_block4
  · exact qTableP0T11_block5
  · exact qTableP0T11_block6
  · exact qTableP0T11_block7
  · exact qTableP0T11_block8
  · exact qTableP0T11_block9
  · exact qTableP0T11_block10
  · exact qTableP0T11_block11
  · exact qTableP0T11_block12
  · exact qTableP0T11_block13
  · exact qTableP0T11_block14
  · exact qTableP0T11_block15
  · exact qTableP0T11_block16

theorem excludeTableP0T11 : forbidden 1 177147 :=
  rule_out qTableP0T11 (weight_ok _ qTableP0T11_weights) qTableP0T11_all (by decide +kernel) (by decide +kernel)

#print axioms PhaseSix.qTableP0T11_weights
#print axioms PhaseSix.qTableP0T11_block0
#print axioms PhaseSix.qTableP0T11_block1
#print axioms PhaseSix.qTableP0T11_block2
#print axioms PhaseSix.qTableP0T11_block3
#print axioms PhaseSix.qTableP0T11_block4
#print axioms PhaseSix.qTableP0T11_block5
#print axioms PhaseSix.qTableP0T11_block6
#print axioms PhaseSix.qTableP0T11_block7
#print axioms PhaseSix.qTableP0T11_block8
#print axioms PhaseSix.qTableP0T11_block9
#print axioms PhaseSix.qTableP0T11_block10
#print axioms PhaseSix.qTableP0T11_block11
#print axioms PhaseSix.qTableP0T11_block12
#print axioms PhaseSix.qTableP0T11_block13
#print axioms PhaseSix.qTableP0T11_block14
#print axioms PhaseSix.qTableP0T11_block15
#print axioms PhaseSix.qTableP0T11_block16
#print axioms PhaseSix.qTableP0T11_all
#print axioms PhaseSix.excludeTableP0T11
