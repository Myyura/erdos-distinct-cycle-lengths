module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R555
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (301, 302), (294, 294), (348, 348), (271, 272), (335, 336), (278, 278), (325, 326), (303, 304), (301, 302), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1196),[8]⟩,
  ⟨(1207,1210),[26]⟩,
  ⟨(1212,1214),[1]⟩,
  ⟨(1231,1234),[3]⟩,
  ⟨(1419,1420),[0]⟩,
  ⟨(1481,1482),[2]⟩,
  ⟨(1522,1524),[6]⟩,
  ⟨(1527,1528),[7]⟩,
  ⟨(1571,1574),[25]⟩,
  ⟨(1572,1574),[18]⟩,
  ⟨(1613,1616),[14]⟩,
  ⟨(1615,1618),[16]⟩,
  ⟨(1795,1798),[19]⟩,
  ⟨(1836,1840),[22]⟩,
  ⟨(1841,1844),[5]⟩,
  ⟨(1864,1866),[10]⟩,
  ⟨(2062,2066),[4]⟩,
  ⟨(2070,2074),[27]⟩,
  ⟨(2111,2116),[23]⟩,
  ⟨(2131,2134),[9]⟩,
  ⟨(2132,2136),[28]⟩,
  ⟨(2170,2174),[11]⟩,
  ⟨(2172,2176),[12]⟩,
  ⟨(2176,2180),[20]⟩,
  ⟨(2424,2428),[15]⟩,
  ⟨(2446,2450),[24]⟩,
  ⟨(2465,2468),[21]⟩,
  ⟨(2492,2494),[17]⟩,
  ⟨(2493,2496),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R555
