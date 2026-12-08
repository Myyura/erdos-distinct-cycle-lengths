module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R993
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 273), (317, 321), (317, 321), (268, 273), (293, 297), (275, 279), (267, 271), (317, 321), (293, 297), (268, 273), (268, 273), (292, 249), (268, 273), (268, 273), (338, 343)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1164),[3, 12, 28]⟩,
  ⟨(1162,1193),[6]⟩,
  ⟨(1173,1190),[0]⟩,
  ⟨(1396,1419),[26]⟩,
  ⟨(1411,1434),[25]⟩,
  ⟨(1658,1686),[32]⟩,
  ⟨(1684,1705),[18]⟩,
  ⟨(1706,1734),[15]⟩,
  ⟨(1733,1760),[29]⟩,
  ⟨(1810,1832),[7]⟩,
  ⟨(1915,1931),[24, 46]⟩,
  ⟨(1939,1955),[34, 49]⟩,
  ⟨(1982,2013),[4]⟩,
  ⟨(2005,2020),[47]⟩,
  ⟨(2006,2037),[1, 16, 30, 40]⟩,
  ⟨(2019,2051),[5, 27]⟩,
  ⟨(2029,2044),[11, 21, 35, 50]⟩,
  ⟨(2030,2061),[42]⟩,
  ⟨(2043,2075),[2, 17]⟩,
  ⟨(2053,2068),[9]⟩,
  ⟨(2218,2256),[44]⟩,
  ⟨(2245,2282),[33]⟩,
  ⟨(2254,2265),[22]⟩,
  ⟨(2332,2344),[19]⟩,
  ⟨(2380,2392),[36]⟩,
  ⟨(2533,2541),[10, 20]⟩,
  ⟨(2557,2565),[8, 37]⟩,
  ⟨(2616,2655),[13]⟩,
  ⟨(2629,2669),[31, 41]⟩,
  ⟨(2647,2654),[38]⟩,
  ⟨(2653,2693),[14, 43]⟩,
  ⟨(2776,2777),[51]⟩,
  ⟨(2805,2852),[45]⟩,
  ⟨(2902,2904),[23, 39, 48]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R993
