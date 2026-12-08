module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1527
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 281), (322, 322), (309, 306), (268, 267), (280, 279), (312, 311), (325, 325), (309, 309), (307, 307), (264, 266), (312, 310), (350, 348)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1196),[1]⟩,
  ⟨(1201,1205),[8]⟩,
  ⟨(1205,1207),[3, 26]⟩,
  ⟨(1429,1432),[18]⟩,
  ⟨(1476,1481),[16]⟩,
  ⟨(1486,1491),[7]⟩,
  ⟨(1490,1493),[14]⟩,
  ⟨(1539,1546),[0]⟩,
  ⟨(1560,1563),[6]⟩,
  ⟨(1585,1590),[25]⟩,
  ⟨(1611,1618),[2]⟩,
  ⟨(1753,1759),[5]⟩,
  ⟨(1794,1796),[19]⟩,
  ⟨(1835,1841),[10]⟩,
  ⟨(1880,1884),[22]⟩,
  ⟨(2059,2064),[20]⟩,
  ⟨(2065,2068),[12]⟩,
  ⟨(2079,2080),[11]⟩,
  ⟨(2096,2101),[27]⟩,
  ⟨(2116,2123),[9]⟩,
  ⟨(2132,2135),[4]⟩,
  ⟨(2157,2162),[23]⟩,
  ⟨(2168,2173),[28]⟩,
  ⟨(2396,2404),[13]⟩,
  ⟨(2428,2432),[21]⟩,
  ⟨(2428,2436),[24]⟩,
  ⟨(2457,2467),[17]⟩,
  ⟨(2467,2475),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1527
