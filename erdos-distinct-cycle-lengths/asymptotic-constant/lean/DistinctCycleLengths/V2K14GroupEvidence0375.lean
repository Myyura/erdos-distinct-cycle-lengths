module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R375
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 345), (278, 276), (301, 297), (336, 337), (317, 313), (301, 298), (323, 327), (329, 331), (311, 310), (280, 281), (296, 297), (225, 227)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1152,1160),[3]⟩,
  ⟨(1187,1189),[8]⟩,
  ⟨(1231,1235),[1]⟩,
  ⟨(1243,1249),[26]⟩,
  ⟨(1423,1424),[2]⟩,
  ⟨(1425,1430),[6]⟩,
  ⟨(1462,1463),[25]⟩,
  ⟨(1509,1510),[0]⟩,
  ⟨(1576,1579),[16]⟩,
  ⟨(1587,1588),[14]⟩,
  ⟨(1590,1591),[18]⟩,
  ⟨(1615,1616),[7]⟩,
  ⟨(1790,1792),[10]⟩,
  ⟨(1810,1816),[19]⟩,
  ⟨(1831,1839),[5]⟩,
  ⟨(1839,1843),[22]⟩,
  ⟨(2019,2020),[28]⟩,
  ⟨(2067,2068),[4]⟩,
  ⟨(2100,2105),[23]⟩,
  ⟨(2104,2107),[27]⟩,
  ⟨(2132,2137),[20]⟩,
  ⟨(2157,2162),[9]⟩,
  ⟨(2163,2164),[12]⟩,
  ⟨(2173,2174),[11]⟩,
  ⟨(2392,2394),[13]⟩,
  ⟨(2406,2410),[15]⟩,
  ⟨(2411,2421),[21]⟩,
  ⟨(2455,2459),[17]⟩,
  ⟨(2518,2522),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R375
