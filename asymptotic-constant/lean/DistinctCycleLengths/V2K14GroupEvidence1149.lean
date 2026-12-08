module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1149
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(368, 355), (324, 328), (250, 257), (336, 352), (326, 342), (324, 328), (270, 260), (270, 260), (262, 233), (324, 328), (314, 338), (263, 270)]
def word : Nat → Nat := fun i => (masks0_47[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1183),[1]⟩,
  ⟨(1176,1188),[19]⟩,
  ⟨(1187,1194),[22]⟩,
  ⟨(1207,1224),[0]⟩,
  ⟨(1416,1423),[8]⟩,
  ⟨(1429,1433),[10, 28]⟩,
  ⟨(1563,1630),[6]⟩,
  ⟨(1586,1604),[7]⟩,
  ⟨(1592,1630),[5]⟩,
  ⟨(1622,1623),[3, 15]⟩,
  ⟨(1727,1749),[23]⟩,
  ⟨(1806,1839),[20]⟩,
  ⟨(1842,1843),[11]⟩,
  ⟨(1865,1893),[2]⟩,
  ⟨(1936,1963),[26]⟩,
  ⟨(2093,2137),[4, 16]⟩,
  ⟨(2103,2150),[18]⟩,
  ⟨(2106,2144),[25]⟩,
  ⟨(2113,2114),[9, 27]⟩,
  ⟨(2132,2150),[17]⟩,
  ⟨(2383,2397),[12]⟩,
  ⟨(2396,2407),[24]⟩,
  ⟨(2460,2506),[13]⟩,
  ⟨(2513,2549),[21]⟩,
  ⟨(2515,2532),[14]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1149
