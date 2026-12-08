module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R561
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 287), (282, 284), (279, 283), (284, 286), (279, 281), (282, 284), (300, 297), (277, 279), (284, 286), (286, 287), (294, 292), (288, 288)]
def word : Nat → Nat := fun i => (masks0_87[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1126,1137),[6]⟩,
  ⟨(1127,1136),[14]⟩,
  ⟨(1137,1143),[1]⟩,
  ⟨(1147,1148),[15]⟩,
  ⟨(1149,1151),[3]⟩,
  ⟨(1152,1153),[13]⟩,
  ⟨(1685,1699),[22]⟩,
  ⟨(1696,1705),[19]⟩,
  ⟨(1700,1708),[23]⟩,
  ⟨(1700,1711),[16]⟩,
  ⟨(1701,1711),[4]⟩,
  ⟨(1701,1712),[11]⟩,
  ⟨(1705,1714),[8]⟩,
  ⟨(1708,1715),[18]⟩,
  ⟨(1708,1716),[25]⟩,
  ⟨(1710,1718),[5]⟩,
  ⟨(1717,1726),[10]⟩,
  ⟨(1720,1723),[17]⟩,
  ⟨(1720,1726),[0]⟩,
  ⟨(1723,1725),[27]⟩,
  ⟨(1729,1730),[9]⟩,
  ⟨(1729,1733),[2]⟩,
  ⟨(2264,2280),[26]⟩,
  ⟨(2269,2280),[21]⟩,
  ⟨(2278,2289),[7]⟩,
  ⟨(2281,2290),[20]⟩,
  ⟨(2288,2294),[24]⟩,
  ⟨(2296,2303),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R561
