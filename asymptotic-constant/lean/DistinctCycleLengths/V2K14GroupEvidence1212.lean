module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1212
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 261), (357, 355), (302, 274), (292, 284), (128, 145), (278, 274), (278, 274), (352, 370), (347, 341), (347, 341), (281, 271), (269, 288)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(951,986),[14]⟩,
  ⟨(953,975),[13]⟩,
  ⟨(1105,1107),[0]⟩,
  ⟨(1106,1107),[2]⟩,
  ⟨(1389,1412),[7]⟩,
  ⟨(1397,1414),[17]⟩,
  ⟨(1518,1519),[12]⟩,
  ⟨(1571,1572),[15]⟩,
  ⟨(1638,1673),[1]⟩,
  ⟨(1644,1660),[3]⟩,
  ⟨(1649,1665),[21]⟩,
  ⟨(1660,1693),[5]⟩,
  ⟨(1666,1702),[22]⟩,
  ⟨(1677,1681),[4]⟩,
  ⟨(1678,1685),[23]⟩,
  ⟨(1913,1948),[8]⟩,
  ⟨(1918,1953),[18]⟩,
  ⟨(1925,1931),[9]⟩,
  ⟨(1930,1936),[19]⟩,
  ⟨(1947,1973),[20]⟩,
  ⟨(1948,1962),[10]⟩,
  ⟨(2049,2086),[11]⟩,
  ⟨(2102,2140),[16]⟩,
  ⟨(2194,2219),[6]⟩,
  ⟨(2199,2224),[24]⟩,
  ⟨(2513,2553),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1212
