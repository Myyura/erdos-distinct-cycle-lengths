module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R744
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 293), (277, 272), (319, 314), (296, 291), (305, 301), (301, 297), (351, 346), (269, 264), (294, 290), (289, 285), (327, 322), (351, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1186),[3]⟩,
  ⟨(1185,1203),[26]⟩,
  ⟨(1188,1206),[1]⟩,
  ⟨(1228,1246),[8]⟩,
  ⟨(1417,1440),[14]⟩,
  ⟨(1447,1470),[18]⟩,
  ⟨(1475,1498),[16]⟩,
  ⟨(1519,1542),[25]⟩,
  ⟨(1534,1557),[7]⟩,
  ⟨(1596,1619),[6]⟩,
  ⟨(1600,1623),[0]⟩,
  ⟨(1600,1625),[2]⟩,
  ⟨(1783,1811),[22]⟩,
  ⟨(1812,1838),[5]⟩,
  ⟨(1814,1842),[10]⟩,
  ⟨(1833,1861),[19]⟩,
  ⟨(2049,2082),[20]⟩,
  ⟨(2063,2094),[23]⟩,
  ⟨(2074,2105),[11]⟩,
  ⟨(2093,2124),[27]⟩,
  ⟨(2093,2126),[28]⟩,
  ⟨(2132,2163),[12]⟩,
  ⟨(2136,2169),[9]⟩,
  ⟨(2140,2171),[4]⟩,
  ⟨(2419,2457),[21]⟩,
  ⟨(2427,2463),[24]⟩,
  ⟨(2431,2469),[15]⟩,
  ⟨(2438,2474),[13]⟩,
  ⟨(2473,2511),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R744
