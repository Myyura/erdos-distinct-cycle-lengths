module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1257
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (345, 370), (345, 370), (342, 311), (345, 321), (308, 308), (302, 302), (276, 277), (278, 277), (276, 277), (240, 229), (274, 282)]
def word : Nat → Nat := fun i => (masks0_63[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(909,963),[14]⟩,
  ⟨(930,969),[1]⟩,
  ⟨(1104,1113),[24]⟩,
  ⟨(1121,1124),[2]⟩,
  ⟨(1404,1411),[7]⟩,
  ⟨(1406,1408),[3]⟩,
  ⟨(1468,1515),[12]⟩,
  ⟨(1574,1632),[0]⟩,
  ⟨(1633,1651),[9]⟩,
  ⟨(1637,1646),[5]⟩,
  ⟨(1670,1680),[25]⟩,
  ⟨(1675,1679),[15]⟩,
  ⟨(1679,1680),[8]⟩,
  ⟨(1686,1696),[4]⟩,
  ⟨(1690,1691),[19]⟩,
  ⟨(1904,1919),[17]⟩,
  ⟨(1909,1919),[10]⟩,
  ⟨(1920,1930),[21]⟩,
  ⟨(1925,1926),[6]⟩,
  ⟨(1958,1967),[20]⟩,
  ⟨(1959,1963),[16]⟩,
  ⟨(2025,2091),[13]⟩,
  ⟨(2130,2181),[23]⟩,
  ⟨(2192,2199),[18]⟩,
  ⟨(2196,2198),[22]⟩,
  ⟨(2536,2541),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1257
