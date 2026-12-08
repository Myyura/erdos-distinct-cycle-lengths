module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3049
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 269), (292, 293), (341, 342), (268, 269), (292, 293), (106, 170), (292, 293), (268, 269), (341, 342), (268, 269), (268, 269), (317, 381), (48, 112)]
def word : Nat → Nat := fun i => (masks0_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(925,1055),[2]⟩,
  ⟨(974,977),[14]⟩,
  ⟨(1120,1124),[3, 6]⟩,
  ⟨(1299,1431),[0]⟩,
  ⟨(1300,1431),[24]⟩,
  ⟨(1461,1593),[9]⟩,
  ⟨(1510,1515),[17]⟩,
  ⟨(1591,1724),[15, 18, 23]⟩,
  ⟨(1592,1724),[1, 8, 12]⟩,
  ⟨(1656,1662),[10]⟩,
  ⟨(1883,2017),[4, 7, 11]⟩,
  ⟨(1884,2017),[16, 19, 21]⟩,
  ⟨(1997,2131),[13]⟩,
  ⟨(2046,2053),[22]⟩,
  ⟨(2175,2310),[20]⟩,
  ⟨(2176,2310),[5]⟩,
  ⟨(2387,2522),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3049
