module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1646
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 291), (265, 270), (289, 291), (287, 293), (270, 269), (288, 289), (267, 271), (288, 291), (283, 288), (268, 264), (286, 291), (290, 295)]
def word : Nat → Nat := fun i => (masks0_101[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1107,1121),[7]⟩,
  ⟨(1110,1114),[3]⟩,
  ⟨(1113,1121),[1, 19]⟩,
  ⟨(1145,1159),[23]⟩,
  ⟨(1158,1170),[0]⟩,
  ⟨(1679,1695),[26]⟩,
  ⟨(1680,1704),[9]⟩,
  ⟨(1680,1706),[10]⟩,
  ⟨(1682,1698),[13]⟩,
  ⟨(1686,1698),[21]⟩,
  ⟨(1686,1700),[25]⟩,
  ⟨(1686,1704),[16]⟩,
  ⟨(1687,1705),[14]⟩,
  ⟨(1687,1707),[15]⟩,
  ⟨(1687,1709),[2]⟩,
  ⟨(1689,1701),[6]⟩,
  ⟨(1690,1694),[24]⟩,
  ⟨(1690,1702),[4]⟩,
  ⟨(1691,1701),[18]⟩,
  ⟨(1691,1705),[8]⟩,
  ⟨(1693,1695),[5]⟩,
  ⟨(2220,2240),[20]⟩,
  ⟨(2223,2237),[11]⟩,
  ⟨(2259,2283),[27]⟩,
  ⟨(2260,2278),[12]⟩,
  ⟨(2260,2286),[22]⟩,
  ⟨(2270,2288),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1646
