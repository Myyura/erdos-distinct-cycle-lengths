module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1010
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(135, 136), (155, 150), (131, 144), (139, 134), (149, 162), (163, 164), (157, 170), (159, 148), (151, 134), (153, 154), (177, 166), (161, 162)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1200),[8]⟩,
  ⟨(1204,1224),[3]⟩,
  ⟨(1212,1240),[26]⟩,
  ⟨(1228,1232),[1]⟩,
  ⟨(1426,1436),[7]⟩,
  ⟨(1432,1434),[18]⟩,
  ⟨(1464,1502),[14]⟩,
  ⟨(1466,1548),[0]⟩,
  ⟨(1548,1574),[16]⟩,
  ⟨(1548,1622),[25]⟩,
  ⟨(1562,1584),[2]⟩,
  ⟨(1622,1632),[6]⟩,
  ⟨(1764,1836),[10]⟩,
  ⟨(1816,1852),[5]⟩,
  ⟨(1820,1832),[22]⟩,
  ⟨(1836,1860),[19]⟩,
  ⟨(2078,2080),[27]⟩,
  ⟨(2084,2106),[11]⟩,
  ⟨(2112,2146),[23]⟩,
  ⟨(2116,2126),[20]⟩,
  ⟨(2116,2174),[28]⟩,
  ⟨(2118,2120),[9]⟩,
  ⟨(2146,2196),[4]⟩,
  ⟨(2168,2178),[12]⟩,
  ⟨(2388,2420),[13]⟩,
  ⟨(2428,2468),[15]⟩,
  ⟨(2440,2472),[21]⟩,
  ⟨(2444,2448),[17, 24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1010
