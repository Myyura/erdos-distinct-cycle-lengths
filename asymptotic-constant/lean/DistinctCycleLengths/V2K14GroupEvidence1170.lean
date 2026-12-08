module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1170
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 263), (341, 321), (290, 289), (270, 280), (171, 161), (270, 283), (274, 272), (353, 308), (309, 363), (331, 356), (276, 268), (295, 275)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(892,945),[14]⟩,
  ⟨(916,987),[13]⟩,
  ⟨(1098,1115),[2]⟩,
  ⟨(1106,1107),[0]⟩,
  ⟨(1377,1399),[17]⟩,
  ⟨(1381,1417),[7]⟩,
  ⟨(1473,1549),[15]⟩,
  ⟨(1479,1549),[12]⟩,
  ⟨(1631,1655),[1]⟩,
  ⟨(1638,1653),[3]⟩,
  ⟨(1644,1667),[21]⟩,
  ⟨(1652,1653),[23]⟩,
  ⟨(1668,1670),[22]⟩,
  ⟨(1674,1702),[4]⟩,
  ⟨(1678,1679),[5]⟩,
  ⟨(1892,1928),[9]⟩,
  ⟨(1907,1946),[8]⟩,
  ⟨(1924,1965),[18]⟩,
  ⟨(1928,1942),[19]⟩,
  ⟨(1931,1966),[20]⟩,
  ⟨(1949,1956),[10]⟩,
  ⟨(1995,2106),[11]⟩,
  ⟨(2021,2074),[16]⟩,
  ⟨(2199,2219),[24]⟩,
  ⟨(2205,2207),[6]⟩,
  ⟨(2438,2472),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1170
