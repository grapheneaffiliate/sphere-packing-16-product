import OrbitSix

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix

variable {I J : Type*}

abbrev Pos := Fin 16
abbrev Vec := Pos → ℤ

/- Tempest's six-frame, with signs written by rows and the extended
   Hamming coordinate labels in the same order. -/
def mask (i : Pos) : ℕ :=
  ([0,21845,39321,13107,57825,34695,11565,19275,
    65025,43095,25245,50235,3825,22695,37485,13515][i.val]?).getD 0

def label (j : Pos) : ℕ :=
  ([14,9,5,13,3,11,7,15,1,6,10,2,12,4,8,0][j.val]?).getD 0

def B (i j : Pos) : ℤ :=
  (if (mask i).testBit j.val then -1 else 1) - (if i=j then 4 else 0)

def pick (k : Fin 4) (j : Pos) : ℤ := if (label j).testBit k.val then 1 else 0

def spin (x : Vec) : Vec := fun j => ∑ i, x i * B i j

def normSq (x : Vec) : ℤ := ∑ i, x i^2

def Checks (a : Vec) : Prop :=
  (∀ i, 6 ∣ a i ∧ 12 ∣ a i-a 0) ∧
  (24 ∣ ∑ i, a i) ∧
  ∀ k, 24 ∣ ∑ i, pick k i * a i

instance (a : Vec) : Decidable (Checks a) := by unfold Checks;infer_instance

def binGen (k : Fin 4) (j : Pos) : ℤ :=
  if (([39183,240,43520,52224][k.val]?).getD (0:ℕ)).testBit j.val then 1 else 0

def terGen (k : Fin 8) (j : Pos) : ℤ :=
  if (([65024,43008,25088,50176,3584,22528,37376,13312][k.val]?).getD (0:ℕ)).testBit j.val then 2 else
  if (([65281,65282,65284,65288,65296,65312,65344,65408][k.val]?).getD (0:ℕ)).testBit j.val then 1 else 0

def binPivot (k : Fin 4) : Pos := ([0,4,9,10][k.val]?).getD 0
def terPivot (k : Fin 8) : Pos := ⟨k.val,by omega⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem gramB : ∀ i j : Pos, (∑ k, B i k * B j k) = if i=j then 24 else 0 := by
  decide +kernel

theorem separates_bits : ∀ i j : Pos, i≠j → ∃ k,
    (pick k i=1 ∧ pick k j=0) ∨ (pick k i=0 ∧ pick k j=1) := by
  decide +kernel

theorem binSys : ∀ i j : Fin 4, binGen i (binPivot j) = if i=j then 1 else 0 := by
  decide +kernel

theorem terSys : ∀ i j : Fin 8, terGen i (terPivot j) = if i=j then 1 else 0 := by
  decide +kernel

theorem six_check : ∀ i, Checks (fun j => 6*B i j) := by decide +kernel

theorem two_check : ∀ k, Checks (spin (fun j => 3*binGen k j)) := by decide +kernel

theorem three_check : ∀ k, Checks (spin (fun j => 4*terGen k j)) := by decide +kernel

#print axioms PhaseSix.gramB
#print axioms PhaseSix.separates_bits
#print axioms PhaseSix.binSys
#print axioms PhaseSix.terSys
#print axioms PhaseSix.six_check
#print axioms PhaseSix.two_check
#print axioms PhaseSix.three_check
