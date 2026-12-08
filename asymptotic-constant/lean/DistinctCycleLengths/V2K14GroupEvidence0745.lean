module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R745
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 293), (277, 272), (319, 314), (296, 291), (305, 301), (302, 298), (351, 346), (269, 264), (294, 290), (289, 285), (327, 322), (351, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1187),[3]⟩,
  ⟨(1185,1203),[26]⟩,
  ⟨(1188,1206),[1]⟩,
  ⟨(1228,1246),[8]⟩,
  ⟨(1418,1441),[14]⟩,
  ⟨(1447,1470),[18]⟩,
  ⟨(1476,1499),[16]⟩,
  ⟨(1520,1543),[25]⟩,
  ⟨(1534,1557),[7]⟩,
  ⟨(1597,1620),[6]⟩,
  ⟨(1600,1623),[0]⟩,
  ⟨(1600,1625),[2]⟩,
  ⟨(1784,1812),[22]⟩,
  ⟨(1813,1839),[5]⟩,
  ⟨(1814,1842),[10]⟩,
  ⟨(1833,1861),[19]⟩,
  ⟨(2049,2082),[20]⟩,
  ⟨(2064,2095),[23]⟩,
  ⟨(2075,2106),[11]⟩,
  ⟨(2093,2124),[27]⟩,
  ⟨(2093,2126),[28]⟩,
  ⟨(2133,2164),[12]⟩,
  ⟨(2136,2169),[9]⟩,
  ⟨(2141,2172),[4]⟩,
  ⟨(2419,2457),[21]⟩,
  ⟨(2428,2464),[24]⟩,
  ⟨(2432,2470),[15]⟩,
  ⟨(2439,2475),[13]⟩,
  ⟨(2474,2512),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R745
