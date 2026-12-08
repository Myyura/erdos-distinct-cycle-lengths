module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1477
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 315), (329, 362), (303, 306), (300, 310), (255, 257), (283, 282), (333, 318), (293, 295), (248, 248), (290, 273), (316, 309), (293, 285)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1146,1167),[22]⟩,
  ⟨(1159,1182),[20]⟩,
  ⟨(1163,1198),[7]⟩,
  ⟨(1163,1207),[3]⟩,
  ⟨(1185,1216),[0]⟩,
  ⟨(1194,1204),[1]⟩,
  ⟨(1655,1669),[11]⟩,
  ⟨(1668,1681),[10]⟩,
  ⟨(1704,1705),[24]⟩,
  ⟨(1704,1730),[23]⟩,
  ⟨(1715,1763),[13]⟩,
  ⟨(1735,1754),[18]⟩,
  ⟨(1742,1802),[8]⟩,
  ⟨(1765,1820),[16]⟩,
  ⟨(1766,1792),[21]⟩,
  ⟨(1770,1793),[4]⟩,
  ⟨(1779,1793),[26]⟩,
  ⟨(1789,1790),[2]⟩,
  ⟨(1827,1882),[14]⟩,
  ⟨(1834,1848),[15]⟩,
  ⟨(1853,1864),[6]⟩,
  ⟨(1857,1887),[5]⟩,
  ⟨(2331,2339),[19]⟩,
  ⟨(2346,2376),[9]⟩,
  ⟨(2351,2369),[25]⟩,
  ⟨(2358,2397),[27]⟩,
  ⟨(2361,2362),[12]⟩,
  ⟨(2372,2406),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1477
