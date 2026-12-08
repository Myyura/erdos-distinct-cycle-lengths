module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R394
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 289), (269, 268), (348, 348), (310, 306), (304, 304), (291, 289), (343, 346), (307, 305), (262, 258), (316, 316), (314, 315), (338, 342)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1178),[1]⟩,
  ⟨(1210,1214),[8]⟩,
  ⟨(1221,1224),[3]⟩,
  ⟨(1225,1228),[26]⟩,
  ⟨(1457,1468),[14]⟩,
  ⟨(1509,1512),[25]⟩,
  ⟨(1519,1526),[16]⟩,
  ⟨(1547,1554),[7]⟩,
  ⟨(1564,1572),[18]⟩,
  ⟨(1602,1608),[6]⟩,
  ⟨(1612,1619),[2]⟩,
  ⟨(1624,1629),[0]⟩,
  ⟨(1778,1784),[10]⟩,
  ⟨(1814,1820),[22]⟩,
  ⟨(1861,1864),[5]⟩,
  ⟨(1918,1919),[19]⟩,
  ⟨(2055,2062),[23]⟩,
  ⟨(2072,2082),[11]⟩,
  ⟨(2134,2140),[12]⟩,
  ⟨(2145,2150),[9]⟩,
  ⟨(2152,2154),[4, 28]⟩,
  ⟨(2162,2166),[27]⟩,
  ⟨(2162,2168),[20]⟩,
  ⟨(2454,2460),[24]⟩,
  ⟨(2463,2470),[13]⟩,
  ⟨(2487,2488),[21]⟩,
  ⟨(2508,2510),[15]⟩,
  ⟨(2540,2542),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R394
