module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R887
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 301), (345, 350), (307, 312), (292, 299), (252, 256), (289, 292), (326, 332), (288, 295), (244, 249), (286, 289), (309, 314), (283, 289)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1141,1165),[22]⟩,
  ⟨(1172,1190),[20]⟩,
  ⟨(1177,1201),[0]⟩,
  ⟨(1178,1196),[3]⟩,
  ⟨(1179,1201),[1]⟩,
  ⟨(1185,1203),[7]⟩,
  ⟨(1646,1674),[11]⟩,
  ⟨(1668,1702),[24]⟩,
  ⟨(1673,1699),[10]⟩,
  ⟨(1695,1727),[23]⟩,
  ⟨(1733,1763),[18]⟩,
  ⟨(1737,1765),[13]⟩,
  ⟨(1748,1780),[8]⟩,
  ⟨(1752,1788),[21]⟩,
  ⟨(1765,1795),[4]⟩,
  ⟨(1772,1804),[2]⟩,
  ⟨(1778,1808),[16]⟩,
  ⟨(1779,1809),[26]⟩,
  ⟨(1835,1869),[14]⟩,
  ⟨(1838,1870),[15]⟩,
  ⟨(1853,1885),[5]⟩,
  ⟨(1856,1886),[6]⟩,
  ⟨(2326,2366),[19]⟩,
  ⟨(2340,2382),[25]⟩,
  ⟨(2342,2386),[27]⟩,
  ⟨(2343,2383),[9]⟩,
  ⟨(2348,2388),[12]⟩,
  ⟨(2365,2407),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R887
