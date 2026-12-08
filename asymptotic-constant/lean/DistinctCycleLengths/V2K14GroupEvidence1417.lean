module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1417
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (299, 302), (297, 294), (302, 304), (272, 272), (332, 336), (279, 278), (350, 348), (270, 272), (323, 326), (299, 302), (336, 336)]
def word : Nat → Nat := fun i => (masks0_78[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1196),[22]⟩,
  ⟨(1211,1214),[0]⟩,
  ⟨(1227,1234),[1]⟩,
  ⟨(1251,1254),[21]⟩,
  ⟨(1420,1422),[7]⟩,
  ⟨(1481,1482),[8]⟩,
  ⟨(1516,1524),[10]⟩,
  ⟨(1525,1530),[5]⟩,
  ⟨(1528,1532),[15]⟩,
  ⟨(1560,1572),[3]⟩,
  ⟨(1565,1574),[4]⟩,
  ⟨(1611,1618),[26]⟩,
  ⟨(1745,1754),[13]⟩,
  ⟨(1840,1844),[2]⟩,
  ⟨(1861,1866),[23]⟩,
  ⟨(1880,1884),[19]⟩,
  ⟨(2055,2066),[9]⟩,
  ⟨(2115,2118),[27]⟩,
  ⟨(2128,2136),[6]⟩,
  ⟨(2134,2135),[16]⟩,
  ⟨(2150,2160),[25]⟩,
  ⟨(2165,2174),[17]⟩,
  ⟨(2170,2176),[18]⟩,
  ⟨(2174,2180),[28]⟩,
  ⟨(2374,2384),[11]⟩,
  ⟨(2412,2424),[14]⟩,
  ⟨(2443,2450),[12]⟩,
  ⟨(2490,2496),[24]⟩,
  ⟨(2493,2494),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1417
