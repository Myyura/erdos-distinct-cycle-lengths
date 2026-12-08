module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R454
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 289), (344, 345), (278, 274), (302, 298), (273, 276), (340, 340), (272, 272), (302, 298), (343, 341), (281, 283), (323, 322), (297, 299)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1198),[26]⟩,
  ⟨(1214,1215),[8]⟩,
  ⟨(1228,1232),[1]⟩,
  ⟨(1242,1243),[3]⟩,
  ⟨(1408,1410),[0]⟩,
  ⟨(1442,1451),[18]⟩,
  ⟨(1474,1483),[7]⟩,
  ⟨(1512,1514),[2]⟩,
  ⟨(1513,1516),[6]⟩,
  ⟨(1534,1540),[16]⟩,
  ⟨(1570,1576),[14]⟩,
  ⟨(1600,1605),[25]⟩,
  ⟨(1726,1727),[19]⟩,
  ⟨(1783,1784),[5]⟩,
  ⟨(1870,1879),[22]⟩,
  ⟨(1894,1897),[10]⟩,
  ⟨(2060,2062),[27]⟩,
  ⟨(2095,2104),[4]⟩,
  ⟨(2096,2103),[20]⟩,
  ⟨(2128,2135),[9]⟩,
  ⟨(2132,2134),[12]⟩,
  ⟨(2162,2168),[28]⟩,
  ⟨(2168,2170),[11]⟩,
  ⟨(2187,2188),[23]⟩,
  ⟨(2392,2402),[17]⟩,
  ⟨(2402,2408),[15]⟩,
  ⟨(2406,2409),[21]⟩,
  ⟨(2412,2419),[24]⟩,
  ⟨(2446,2452),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R454
