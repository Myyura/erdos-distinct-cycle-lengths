module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1509
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 269), (372, 382), (279, 275), (280, 281), (133, 132), (277, 281), (282, 282), (376, 385), (326, 323), (336, 332), (270, 272), (286, 287)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(927,932),[13]⟩,
  ⟨(1019,1036),[14]⟩,
  ⟨(1112,1116),[0]⟩,
  ⟨(1115,1122),[2]⟩,
  ⟨(1387,1393),[7]⟩,
  ⟨(1407,1412),[17]⟩,
  ⟨(1505,1507),[12]⟩,
  ⟨(1593,1610),[15]⟩,
  ⟨(1659,1660),[1]⟩,
  ⟨(1662,1665),[21]⟩,
  ⟨(1667,1674),[5]⟩,
  ⟨(1667,1675),[23]⟩,
  ⟨(1674,1678),[3]⟩,
  ⟨(1678,1689),[22]⟩,
  ⟨(1688,1690),[4]⟩,
  ⟨(1934,1941),[9]⟩,
  ⟨(1942,1946),[19]⟩,
  ⟨(1945,1955),[8]⟩,
  ⟨(1948,1953),[10]⟩,
  ⟨(1958,1970),[20]⟩,
  ⟨(1962,1963),[18]⟩,
  ⟨(2043,2051),[11]⟩,
  ⟨(2136,2158),[16]⟩,
  ⟨(2223,2225),[24]⟩,
  ⟨(2225,2236),[6]⟩,
  ⟨(2528,2541),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1509
