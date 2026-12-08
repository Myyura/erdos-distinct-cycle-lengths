module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1631
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(256, 258), (333, 329), (291, 287), (273, 280), (167, 165), (275, 279), (274, 276), (337, 322), (336, 340), (340, 345), (273, 269), (285, 281)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(909,926),[14]⟩,
  ⟨(949,954),[13]⟩,
  ⟨(1105,1106),[0]⟩,
  ⟨(1105,1107),[2]⟩,
  ⟨(1388,1391),[17]⟩,
  ⟨(1400,1402),[7]⟩,
  ⟨(1499,1519),[15]⟩,
  ⟨(1510,1521),[12]⟩,
  ⟨(1642,1649),[1]⟩,
  ⟨(1643,1653),[3]⟩,
  ⟨(1651,1662),[21]⟩,
  ⟨(1652,1660),[23]⟩,
  ⟨(1667,1673),[22]⟩,
  ⟨(1674,1679),[5]⟩,
  ⟨(1683,1690),[4]⟩,
  ⟨(1912,1917),[9]⟩,
  ⟨(1925,1932),[8]⟩,
  ⟨(1925,1939),[19]⟩,
  ⟨(1934,1950),[18]⟩,
  ⟨(1941,1950),[20]⟩,
  ⟨(1947,1959),[10]⟩,
  ⟨(2042,2056),[16]⟩,
  ⟨(2045,2065),[11]⟩,
  ⟨(2198,2219),[24]⟩,
  ⟨(2202,2206),[6]⟩,
  ⟨(2458,2459),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1631
