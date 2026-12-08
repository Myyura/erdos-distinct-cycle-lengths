module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R855
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 269), (336, 336), (278, 279), (317, 314), (288, 288), (327, 323), (262, 263), (357, 354), (297, 301), (269, 266), (318, 319), (331, 329)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1185),[26]⟩,
  ⟨(1204,1210),[3]⟩,
  ⟨(1207,1212),[1]⟩,
  ⟨(1232,1233),[8]⟩,
  ⟨(1419,1426),[7]⟩,
  ⟨(1424,1428),[0]⟩,
  ⟨(1482,1486),[18]⟩,
  ⟨(1500,1507),[6]⟩,
  ⟨(1525,1526),[2]⟩,
  ⟨(1596,1602),[14]⟩,
  ⟨(1598,1607),[16]⟩,
  ⟨(1626,1630),[25]⟩,
  ⟨(1744,1745),[5]⟩,
  ⟨(1814,1824),[19]⟩,
  ⟨(1856,1857),[22]⟩,
  ⟨(1864,1868),[10]⟩,
  ⟨(2072,2073),[11]⟩,
  ⟨(2074,2078),[4, 12]⟩,
  ⟨(2085,2086),[27]⟩,
  ⟨(2096,2100),[9]⟩,
  ⟨(2156,2163),[20]⟩,
  ⟨(2184,2186),[28]⟩,
  ⟨(2200,2201),[23]⟩,
  ⟨(2392,2396),[24]⟩,
  ⟨(2400,2402),[13]⟩,
  ⟨(2450,2455),[17, 21]⟩,
  ⟨(2486,2496),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R855
