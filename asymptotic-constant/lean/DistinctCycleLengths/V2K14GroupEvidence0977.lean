module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R977
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(263, 271), (357, 386), (283, 268), (276, 273), (137, 135), (276, 283), (276, 273), (355, 387), (338, 310), (340, 324), (263, 266), (287, 295)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(900,941),[13]⟩,
  ⟨(975,1044),[14]⟩,
  ⟨(1102,1117),[2]⟩,
  ⟨(1107,1109),[0]⟩,
  ⟨(1382,1391),[7]⟩,
  ⟨(1384,1392),[17]⟩,
  ⟨(1485,1517),[12]⟩,
  ⟨(1558,1609),[15]⟩,
  ⟨(1634,1637),[1]⟩,
  ⟨(1644,1645),[23]⟩,
  ⟨(1649,1662),[3]⟩,
  ⟨(1652,1654),[21]⟩,
  ⟨(1656,1662),[5]⟩,
  ⟨(1669,1683),[22]⟩,
  ⟨(1680,1681),[4]⟩,
  ⟨(1910,1914),[9]⟩,
  ⟨(1917,1934),[19]⟩,
  ⟨(1933,1941),[10]⟩,
  ⟨(1934,1953),[8]⟩,
  ⟨(1934,1963),[20]⟩,
  ⟨(1941,1953),[18]⟩,
  ⟨(2002,2052),[11]⟩,
  ⟨(2086,2136),[16]⟩,
  ⟨(2199,2233),[6]⟩,
  ⟨(2202,2205),[24]⟩,
  ⟨(2501,2504),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R977
