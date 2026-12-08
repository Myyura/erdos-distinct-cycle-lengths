module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1110
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 137), (346, 343), (370, 367), (332, 352), (320, 328), (275, 283), (299, 283), (277, 275), (277, 275), (277, 275), (265, 263), (277, 275)]
def word : Nat → Nat := fun i => (masks0_63[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(929,955),[14]⟩,
  ⟨(973,981),[1]⟩,
  ⟨(1100,1108),[24]⟩,
  ⟨(1104,1116),[2]⟩,
  ⟨(1368,1390),[7]⟩,
  ⟨(1390,1404),[3]⟩,
  ⟨(1483,1505),[12]⟩,
  ⟨(1551,1567),[0]⟩,
  ⟨(1629,1645),[5]⟩,
  ⟨(1633,1641),[4, 19]⟩,
  ⟨(1654,1670),[25]⟩,
  ⟨(1657,1677),[9]⟩,
  ⟨(1689,1693),[8, 15]⟩,
  ⟨(1922,1928),[6, 21]⟩,
  ⟨(1922,1940),[16]⟩,
  ⟨(1928,1934),[10, 17]⟩,
  ⟨(1940,1958),[20]⟩,
  ⟨(2045,2059),[13]⟩,
  ⟨(2101,2121),[23]⟩,
  ⟨(2179,2199),[22]⟩,
  ⟨(2211,2227),[18]⟩,
  ⟨(2496,2506),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1110
