module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R382
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (304, 301), (307, 310), (347, 350), (303, 306), (313, 315), (268, 265), (322, 326), (302, 298), (300, 297), (277, 276), (260, 260)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1205),[22]⟩,
  ⟨(1214,1220),[0]⟩,
  ⟨(1223,1224),[3]⟩,
  ⟨(1229,1230),[9]⟩,
  ⟨(1412,1416),[2]⟩,
  ⟨(1413,1418),[6]⟩,
  ⟨(1457,1461),[28]⟩,
  ⟨(1492,1496),[1]⟩,
  ⟨(1532,1539),[19]⟩,
  ⟨(1558,1565),[7]⟩,
  ⟨(1620,1627),[18]⟩,
  ⟨(1630,1636),[14]⟩,
  ⟨(1797,1803),[25]⟩,
  ⟨(1823,1824),[4]⟩,
  ⟨(1830,1838),[16]⟩,
  ⟨(1837,1838),[10]⟩,
  ⟨(2085,2086),[24]⟩,
  ⟨(2090,2091),[8]⟩,
  ⟨(2091,2093),[12]⟩,
  ⟨(2112,2113),[5]⟩,
  ⟨(2155,2157),[27]⟩,
  ⟨(2156,2168),[15]⟩,
  ⟨(2165,2166),[23]⟩,
  ⟨(2179,2181),[11]⟩,
  ⟨(2397,2403),[26]⟩,
  ⟨(2419,2422),[21]⟩,
  ⟨(2428,2431),[20]⟩,
  ⟨(2438,2446),[17]⟩,
  ⟨(2441,2447),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R382
