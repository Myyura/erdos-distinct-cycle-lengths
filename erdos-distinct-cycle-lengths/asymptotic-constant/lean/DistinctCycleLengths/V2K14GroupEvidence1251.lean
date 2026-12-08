module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1251
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 326), (338, 324), (296, 310), (268, 270), (268, 270), (252, 290), (344, 338), (300, 302), (253, 238), (332, 322), (322, 328), (336, 338)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1204),[8]⟩,
  ⟨(1186,1226),[14]⟩,
  ⟨(1194,1206),[2]⟩,
  ⟨(1228,1232),[3]⟩,
  ⟨(1402,1421),[25]⟩,
  ⟨(1446,1453),[21]⟩,
  ⟨(1447,1448),[7]⟩,
  ⟨(1528,1543),[28]⟩,
  ⟨(1550,1580),[19]⟩,
  ⟨(1586,1608),[1]⟩,
  ⟨(1596,1622),[0]⟩,
  ⟨(1622,1632),[5]⟩,
  ⟨(1707,1734),[9]⟩,
  ⟨(1826,1834),[17]⟩,
  ⟨(1850,1867),[22]⟩,
  ⟨(1890,1894),[6]⟩,
  ⟨(2007,2024),[11]⟩,
  ⟨(2100,2130),[18]⟩,
  ⟨(2105,2114),[10]⟩,
  ⟨(2111,2112),[24]⟩,
  ⟨(2118,2164),[16]⟩,
  ⟨(2129,2150),[13]⟩,
  ⟨(2132,2174),[15]⟩,
  ⟨(2172,2182),[4]⟩,
  ⟨(2380,2389),[23]⟩,
  ⟨(2403,2422),[12]⟩,
  ⟨(2448,2493),[27]⟩,
  ⟨(2458,2507),[26]⟩,
  ⟨(2484,2500),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1251
