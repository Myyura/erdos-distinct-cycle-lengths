module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R670
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 344), (308, 306), (303, 305), (343, 345), (299, 301), (310, 311), (260, 260), (316, 319), (307, 304), (304, 302), (272, 270), (278, 278)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1187),[26]⟩,
  ⟨(1221,1223),[1]⟩,
  ⟨(1224,1225),[3]⟩,
  ⟨(1227,1228),[8]⟩,
  ⟨(1419,1421),[2]⟩,
  ⟨(1421,1424),[6]⟩,
  ⟨(1482,1483),[25]⟩,
  ⟨(1484,1488),[0]⟩,
  ⟨(1540,1546),[16]⟩,
  ⟨(1557,1558),[7]⟩,
  ⟨(1610,1615),[18]⟩,
  ⟨(1621,1625),[14]⟩,
  ⟨(1800,1805),[19]⟩,
  ⟨(1804,1805),[22]⟩,
  ⟨(1832,1833),[5]⟩,
  ⟨(1847,1852),[10]⟩,
  ⟨(2084,2088),[28]⟩,
  ⟨(2091,2092),[9]⟩,
  ⟨(2093,2095),[12]⟩,
  ⟨(2102,2103),[4]⟩,
  ⟨(2145,2148),[20]⟩,
  ⟨(2151,2153),[27]⟩,
  ⟨(2162,2163),[23]⟩,
  ⟨(2172,2176),[11]⟩,
  ⟨(2411,2414),[24]⟩,
  ⟨(2417,2425),[15]⟩,
  ⟨(2424,2425),[21]⟩,
  ⟨(2426,2432),[17]⟩,
  ⟨(2459,2461),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R670
