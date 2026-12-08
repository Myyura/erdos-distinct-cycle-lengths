module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3056
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(341, 342), (341, 342), (117, 129), (268, 269), (268, 269), (328, 340), (59, 71), (268, 245), (280, 305), (268, 269), (292, 293), (292, 293), (268, 269)]
def word : Nat → Nat := fun i => (masks0_112[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(947,973),[2]⟩,
  ⟨(962,989),[14]⟩,
  ⟨(1100,1120),[12]⟩,
  ⟨(1108,1136),[17]⟩,
  ⟨(1321,1325),[0]⟩,
  ⟨(1322,1349),[6]⟩,
  ⟨(1483,1487),[11]⟩,
  ⟨(1510,1515),[3]⟩,
  ⟨(1601,1630),[15]⟩,
  ⟨(1602,1654),[20]⟩,
  ⟨(1613,1618),[4]⟩,
  ⟨(1613,1642),[9]⟩,
  ⟨(1614,1618),[1]⟩,
  ⟨(1614,1642),[10]⟩,
  ⟨(1644,1650),[22]⟩,
  ⟨(1893,1923),[18]⟩,
  ⟨(1893,1947),[23]⟩,
  ⟨(1894,1923),[16]⟩,
  ⟨(1894,1947),[24]⟩,
  ⟨(1905,1935),[13]⟩,
  ⟨(1906,1911),[5]⟩,
  ⟨(2007,2037),[21]⟩,
  ⟨(2029,2046),[8]⟩,
  ⟨(2185,2240),[25]⟩,
  ⟨(2186,2216),[19]⟩,
  ⟨(2409,2416),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3056
