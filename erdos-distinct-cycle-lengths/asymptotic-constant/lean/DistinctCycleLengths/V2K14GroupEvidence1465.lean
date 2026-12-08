module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1465
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(140, 137), (347, 329), (373, 364), (322, 348), (318, 339), (276, 280), (305, 281), (263, 278), (275, 280), (271, 280), (257, 255), (286, 283)]
def word : Nat → Nat := fun i => (masks0_63[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(903,965),[14]⟩,
  ⟨(948,977),[1]⟩,
  ⟨(1095,1121),[24]⟩,
  ⟨(1099,1124),[2]⟩,
  ⟨(1360,1374),[7]⟩,
  ⟨(1401,1407),[3]⟩,
  ⟨(1472,1530),[12]⟩,
  ⟨(1537,1587),[0]⟩,
  ⟨(1619,1643),[19]⟩,
  ⟨(1621,1638),[5]⟩,
  ⟨(1638,1648),[4]⟩,
  ⟨(1643,1664),[9]⟩,
  ⟨(1647,1654),[25]⟩,
  ⟨(1674,1688),[15]⟩,
  ⟨(1693,1701),[8]⟩,
  ⟨(1902,1933),[21]⟩,
  ⟨(1905,1908),[17]⟩,
  ⟨(1905,1935),[16]⟩,
  ⟨(1913,1932),[10]⟩,
  ⟨(1921,1938),[6]⟩,
  ⟨(1960,1962),[20]⟩,
  ⟨(2024,2063),[13]⟩,
  ⟨(2092,2110),[23]⟩,
  ⟨(2182,2191),[22]⟩,
  ⟨(2188,2225),[18]⟩,
  ⟨(2487,2501),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1465
