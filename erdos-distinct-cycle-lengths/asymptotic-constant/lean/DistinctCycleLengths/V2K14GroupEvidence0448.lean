module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R448
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 300), (338, 337), (302, 302), (295, 299), (248, 248), (278, 274), (323, 324), (291, 295), (246, 249), (276, 273), (303, 302), (283, 285)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1143,1153),[22]⟩,
  ⟨(1144,1148),[20]⟩,
  ⟨(1158,1159),[3]⟩,
  ⟨(1162,1164),[7]⟩,
  ⟨(1169,1173),[1]⟩,
  ⟨(1177,1186),[0]⟩,
  ⟨(1626,1628),[11]⟩,
  ⟨(1646,1647),[10]⟩,
  ⟨(1666,1678),[24]⟩,
  ⟨(1687,1696),[23]⟩,
  ⟨(1707,1709),[13]⟩,
  ⟨(1711,1713),[18]⟩,
  ⟨(1737,1744),[8]⟩,
  ⟨(1742,1744),[4]⟩,
  ⟨(1754,1769),[21]⟩,
  ⟨(1755,1756),[16]⟩,
  ⟨(1756,1758),[26]⟩,
  ⟨(1756,1761),[2]⟩,
  ⟨(1815,1817),[15]⟩,
  ⟨(1822,1829),[14]⟩,
  ⟨(1823,1825),[6]⟩,
  ⟨(1832,1835),[5]⟩,
  ⟨(2298,2301),[19]⟩,
  ⟨(2316,2319),[9]⟩,
  ⟨(2319,2327),[25]⟩,
  ⟨(2320,2323),[12]⟩,
  ⟨(2329,2340),[27]⟩,
  ⟨(2338,2342),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R448
