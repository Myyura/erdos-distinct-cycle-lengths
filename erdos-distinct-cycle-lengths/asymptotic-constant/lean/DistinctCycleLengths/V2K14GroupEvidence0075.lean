module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R75
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (299, 302), (297, 294), (350, 348), (270, 272), (332, 336), (279, 278), (323, 326), (302, 304), (299, 302), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1196),[8]⟩,
  ⟨(1203,1210),[26]⟩,
  ⟨(1209,1214),[1]⟩,
  ⟨(1227,1234),[3]⟩,
  ⟨(1420,1422),[0]⟩,
  ⟨(1482,1483),[2]⟩,
  ⟨(1518,1524),[6]⟩,
  ⟨(1528,1532),[7]⟩,
  ⟨(1565,1574),[25]⟩,
  ⟨(1573,1574),[18]⟩,
  ⟨(1608,1616),[14]⟩,
  ⟨(1611,1618),[16]⟩,
  ⟨(1793,1798),[19]⟩,
  ⟨(1832,1840),[22]⟩,
  ⟨(1838,1844),[5]⟩,
  ⟨(1863,1866),[10]⟩,
  ⟨(2055,2066),[4]⟩,
  ⟨(2067,2074),[27]⟩,
  ⟨(2102,2116),[23]⟩,
  ⟨(2128,2136),[28]⟩,
  ⟨(2133,2134),[9]⟩,
  ⟨(2165,2174),[11]⟩,
  ⟨(2168,2176),[12]⟩,
  ⟨(2174,2180),[20]⟩,
  ⟨(2422,2428),[15]⟩,
  ⟨(2443,2450),[24]⟩,
  ⟨(2462,2468),[21]⟩,
  ⟨(2492,2496),[13]⟩,
  ⟨(2493,2494),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R75
