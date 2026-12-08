module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R440
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 293), (352, 340), (312, 302), (296, 290), (256, 248), (296, 282), (332, 322), (292, 286), (248, 243), (292, 279), (316, 305), (288, 280)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1131,1160),[22]⟩,
  ⟨(1152,1196),[20]⟩,
  ⟨(1160,1200),[3]⟩,
  ⟨(1165,1196),[0]⟩,
  ⟨(1165,1200),[1]⟩,
  ⟨(1167,1208),[7]⟩,
  ⟨(1622,1676),[11]⟩,
  ⟨(1647,1704),[10]⟩,
  ⟨(1652,1696),[24]⟩,
  ⟨(1677,1724),[23]⟩,
  ⟨(1707,1764),[18]⟩,
  ⟨(1711,1772),[13]⟩,
  ⟨(1728,1780),[8]⟩,
  ⟨(1736,1780),[21]⟩,
  ⟨(1739,1796),[4]⟩,
  ⟨(1750,1804),[2]⟩,
  ⟨(1754,1812),[16]⟩,
  ⟨(1755,1812),[26]⟩,
  ⟨(1812,1872),[15]⟩,
  ⟨(1813,1868),[14]⟩,
  ⟨(1828,1892),[6]⟩,
  ⟨(1829,1888),[5]⟩,
  ⟨(2292,2368),[19]⟩,
  ⟨(2310,2380),[25]⟩,
  ⟨(2313,2388),[9]⟩,
  ⟨(2316,2384),[27]⟩,
  ⟨(2316,2392),[12]⟩,
  ⟨(2333,2408),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R440
