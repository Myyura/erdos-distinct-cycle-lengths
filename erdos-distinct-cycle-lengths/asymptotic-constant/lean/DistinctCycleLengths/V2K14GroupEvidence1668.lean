module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1668
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(266, 267), (331, 327), (287, 282), (270, 264), (167, 163), (285, 289), (265, 263), (356, 347), (338, 345), (347, 349), (271, 268), (303, 303)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(941,953),[14]⟩,
  ⟨(956,962),[13]⟩,
  ⟨(1116,1126),[0]⟩,
  ⟨(1123,1124),[2]⟩,
  ⟨(1386,1405),[17]⟩,
  ⟨(1406,1408),[7]⟩,
  ⟨(1523,1547),[15]⟩,
  ⟨(1538,1549),[12]⟩,
  ⟨(1633,1644),[1]⟩,
  ⟨(1633,1646),[3]⟩,
  ⟨(1650,1667),[23]⟩,
  ⟨(1678,1688),[5]⟩,
  ⟨(1687,1700),[4]⟩,
  ⟨(1693,1699),[21]⟩,
  ⟨(1711,1719),[22]⟩,
  ⟨(1897,1908),[9]⟩,
  ⟨(1951,1962),[10]⟩,
  ⟨(1958,1960),[8]⟩,
  ⟨(1965,1979),[19]⟩,
  ⟨(1974,1991),[18]⟩,
  ⟨(1983,1999),[20]⟩,
  ⟨(2040,2065),[16]⟩,
  ⟨(2058,2059),[11]⟩,
  ⟨(2230,2240),[6]⟩,
  ⟨(2238,2253),[24]⟩,
  ⟨(2466,2479),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1668
