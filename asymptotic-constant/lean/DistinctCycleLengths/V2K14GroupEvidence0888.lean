module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R888
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 298), (345, 344), (307, 307), (292, 296), (252, 252), (290, 286), (326, 327), (288, 292), (244, 247), (286, 283), (310, 309), (283, 285)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1141,1151),[22]⟩,
  ⟨(1170,1174),[20]⟩,
  ⟨(1177,1178),[3]⟩,
  ⟨(1177,1186),[0]⟩,
  ⟨(1180,1184),[1]⟩,
  ⟨(1184,1186),[7]⟩,
  ⟨(1647,1649),[11]⟩,
  ⟨(1669,1681),[24]⟩,
  ⟨(1673,1674),[10]⟩,
  ⟨(1696,1705),[23]⟩,
  ⟨(1734,1736),[18]⟩,
  ⟨(1737,1739),[13]⟩,
  ⟨(1749,1756),[8]⟩,
  ⟨(1752,1767),[21]⟩,
  ⟨(1765,1767),[4]⟩,
  ⟨(1773,1778),[2]⟩,
  ⟨(1780,1781),[16]⟩,
  ⟨(1780,1782),[26]⟩,
  ⟨(1836,1843),[14]⟩,
  ⟨(1839,1841),[15]⟩,
  ⟨(1854,1857),[5]⟩,
  ⟨(1855,1857),[6]⟩,
  ⟨(2327,2330),[19]⟩,
  ⟨(2340,2348),[25]⟩,
  ⟨(2343,2354),[27]⟩,
  ⟨(2345,2348),[9]⟩,
  ⟨(2350,2353),[12]⟩,
  ⟨(2367,2371),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R888
