module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1339
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 287), (282, 284), (289, 290), (284, 286), (279, 281), (282, 284), (290, 290), (277, 279), (284, 286), (286, 287), (294, 292), (288, 288)]
def word : Nat → Nat := fun i => (masks0_89[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1127,1136),[14]⟩,
  ⟨(1137,1143),[7]⟩,
  ⟨(1138,1145),[3]⟩,
  ⟨(1141,1146),[0]⟩,
  ⟨(1143,1145),[16]⟩,
  ⟨(1152,1153),[13]⟩,
  ⟨(1696,1705),[19]⟩,
  ⟨(1696,1707),[21]⟩,
  ⟨(1697,1707),[18]⟩,
  ⟨(1700,1708),[23]⟩,
  ⟨(1701,1711),[4]⟩,
  ⟨(1704,1714),[15]⟩,
  ⟨(1705,1714),[8]⟩,
  ⟨(1707,1714),[26]⟩,
  ⟨(1708,1716),[25]⟩,
  ⟨(1716,1723),[1]⟩,
  ⟨(1717,1723),[12]⟩,
  ⟨(1717,1726),[10]⟩,
  ⟨(1718,1724),[9]⟩,
  ⟨(1720,1723),[17]⟩,
  ⟨(1721,1724),[6]⟩,
  ⟨(1729,1733),[2]⟩,
  ⟨(2273,2285),[22]⟩,
  ⟨(2277,2286),[24]⟩,
  ⟨(2280,2288),[20]⟩,
  ⟨(2280,2291),[27]⟩,
  ⟨(2280,2292),[11]⟩,
  ⟨(2286,2294),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1339
