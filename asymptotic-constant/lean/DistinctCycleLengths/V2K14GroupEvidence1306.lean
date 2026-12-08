module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1306
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 302), (296, 297), (277, 279), (321, 318), (337, 339), (345, 342), (311, 310), (315, 314), (246, 249), (321, 323), (307, 306), (267, 271)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1177),[8]⟩,
  ⟨(1193,1196),[26]⟩,
  ⟨(1239,1241),[3]⟩,
  ⟨(1244,1245),[1]⟩,
  ⟨(1458,1460),[7]⟩,
  ⟨(1458,1463),[2]⟩,
  ⟨(1480,1482),[25]⟩,
  ⟨(1497,1501),[0]⟩,
  ⟨(1536,1539),[18]⟩,
  ⟨(1551,1552),[6]⟩,
  ⟨(1573,1582),[14]⟩,
  ⟨(1619,1625),[16]⟩,
  ⟨(1742,1743),[10]⟩,
  ⟨(1790,1791),[22]⟩,
  ⟨(1872,1875),[19]⟩,
  ⟨(1891,1892),[5]⟩,
  ⟨(2029,2039),[28]⟩,
  ⟨(2068,2077),[27]⟩,
  ⟨(2095,2098),[9]⟩,
  ⟨(2111,2114),[23]⟩,
  ⟨(2141,2145),[11]⟩,
  ⟨(2174,2176),[20]⟩,
  ⟨(2182,2184),[4]⟩,
  ⟨(2187,2188),[12]⟩,
  ⟨(2389,2390),[13]⟩,
  ⟨(2441,2443),[21, 24]⟩,
  ⟨(2442,2448),[17]⟩,
  ⟨(2469,2470),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1306
