module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1260
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 269), (352, 340), (288, 278), (243, 233), (291, 317), (307, 311), (292, 312), (316, 305), (345, 362), (296, 291), (233, 252), (288, 280)]
def word : Nat → Nat := fun i => (masks0_99[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1133,1167),[3]⟩,
  ⟨(1143,1144),[0]⟩,
  ⟨(1171,1224),[7]⟩,
  ⟨(1180,1181),[1]⟩,
  ⟨(1182,1199),[24]⟩,
  ⟨(1211,1219),[18]⟩,
  ⟨(1634,1643),[5]⟩,
  ⟨(1648,1649),[16]⟩,
  ⟨(1658,1684),[6]⟩,
  ⟨(1663,1699),[17]⟩,
  ⟨(1732,1734),[8]⟩,
  ⟨(1739,1758),[4]⟩,
  ⟨(1747,1769),[2]⟩,
  ⟨(1749,1783),[23]⟩,
  ⟨(1761,1808),[13]⟩,
  ⟨(1770,1786),[14]⟩,
  ⟨(1777,1778),[19]⟩,
  ⟨(1798,1819),[25]⟩,
  ⟨(1852,1891),[10]⟩,
  ⟨(1861,1863),[11]⟩,
  ⟨(1876,1896),[22]⟩,
  ⟨(1887,1904),[21]⟩,
  ⟨(2328,2392),[12]⟩,
  ⟨(2329,2359),[26]⟩,
  ⟨(2336,2359),[9]⟩,
  ⟨(2344,2366),[20]⟩,
  ⟨(2364,2378),[27]⟩,
  ⟨(2376,2377),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1260
