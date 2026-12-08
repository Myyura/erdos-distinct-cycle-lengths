module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1247
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (326, 323), (330, 343), (344, 354), (368, 363), (275, 275), (287, 287), (289, 280), (269, 266), (282, 283), (265, 266), (275, 276)]
def word : Nat → Nat := fun i => (masks0_70[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(921,932),[1]⟩,
  ⟨(981,983),[7]⟩,
  ⟨(1105,1115),[24]⟩,
  ⟨(1109,1111),[5]⟩,
  ⟨(1375,1382),[0]⟩,
  ⟨(1388,1402),[12]⟩,
  ⟨(1500,1511),[3]⟩,
  ⟨(1556,1558),[17]⟩,
  ⟨(1627,1632),[8]⟩,
  ⟨(1648,1649),[14]⟩,
  ⟨(1650,1660),[22]⟩,
  ⟨(1651,1661),[2]⟩,
  ⟨(1653,1654),[16]⟩,
  ⟨(1677,1681),[19]⟩,
  ⟨(1680,1690),[4]⟩,
  ⟨(1896,1918),[9]⟩,
  ⟨(1923,1939),[18]⟩,
  ⟨(1923,1942),[21]⟩,
  ⟨(1925,1947),[10]⟩,
  ⟨(1928,1947),[23]⟩,
  ⟨(1936,1941),[6]⟩,
  ⟨(2050,2051),[20]⟩,
  ⟨(2101,2103),[15]⟩,
  ⟨(2186,2193),[11]⟩,
  ⟨(2214,2216),[25]⟩,
  ⟨(2494,2501),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1247
