module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1101
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 294), (329, 319), (287, 283), (276, 290), (238, 239), (298, 301), (315, 313), (278, 279), (332, 334), (282, 271), (319, 315), (356, 358)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1167,1178),[1]⟩,
  ⟨(1174,1196),[3]⟩,
  ⟨(1197,1207),[26]⟩,
  ⟨(1202,1221),[8]⟩,
  ⟨(1409,1424),[16]⟩,
  ⟨(1415,1417),[18]⟩,
  ⟨(1473,1483),[14]⟩,
  ⟨(1487,1488),[0]⟩,
  ⟨(1502,1514),[7]⟩,
  ⟨(1558,1570),[6]⟩,
  ⟨(1583,1587),[25]⟩,
  ⟨(1588,1606),[2]⟩,
  ⟨(1703,1716),[5]⟩,
  ⟨(1745,1750),[19]⟩,
  ⟨(1829,1839),[22]⟩,
  ⟨(1904,1910),[10]⟩,
  ⟨(1996,2009),[20]⟩,
  ⟨(2058,2065),[27]⟩,
  ⟨(2060,2063),[12]⟩,
  ⟨(2093,2096),[9]⟩,
  ⟨(2095,2110),[4]⟩,
  ⟨(2122,2124),[11]⟩,
  ⟨(2123,2124),[23]⟩,
  ⟨(2159,2183),[28]⟩,
  ⟨(2358,2359),[24]⟩,
  ⟨(2377,2382),[15]⟩,
  ⟨(2421,2433),[17]⟩,
  ⟨(2439,2447),[21]⟩,
  ⟨(2442,2446),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1101
