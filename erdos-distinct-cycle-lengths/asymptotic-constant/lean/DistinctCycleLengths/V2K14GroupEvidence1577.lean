module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1577
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 283), (295, 294), (295, 293), (295, 296), (296, 299), (295, 294), (296, 293), (283, 279), (282, 279), (292, 292), (294, 295), (290, 279)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1145,1156),[22]⟩,
  ⟨(1145,1158),[13]⟩,
  ⟨(1152,1156),[14]⟩,
  ⟨(1154,1164),[0]⟩,
  ⟨(1173,1177),[3]⟩,
  ⟨(1181,1183),[1]⟩,
  ⟨(1730,1743),[25]⟩,
  ⟨(1732,1750),[21]⟩,
  ⟨(1733,1753),[17]⟩,
  ⟨(1734,1751),[9]⟩,
  ⟨(1736,1743),[10]⟩,
  ⟨(1737,1743),[18]⟩,
  ⟨(1738,1751),[11]⟩,
  ⟨(1739,1746),[6]⟩,
  ⟨(1739,1751),[19]⟩,
  ⟨(1739,1753),[2]⟩,
  ⟨(1740,1754),[15]⟩,
  ⟨(1741,1742),[12]⟩,
  ⟨(1741,1751),[4]⟩,
  ⟨(1742,1745),[23]⟩,
  ⟨(1743,1747),[16]⟩,
  ⟨(1744,1745),[8]⟩,
  ⟨(2298,2317),[24, 26]⟩,
  ⟨(2326,2340),[5]⟩,
  ⟨(2327,2332),[27]⟩,
  ⟨(2327,2344),[7]⟩,
  ⟨(2328,2334),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1577
