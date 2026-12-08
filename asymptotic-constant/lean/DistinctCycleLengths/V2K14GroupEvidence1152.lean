module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1152
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 324), (322, 326), (274, 278), (301, 268), (298, 302), (322, 326), (274, 278), (250, 245), (341, 332), (274, 230), (298, 302), (291, 281)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1145,1204),[13]⟩,
  ⟨(1150,1171),[1]⟩,
  ⟨(1159,1185),[0]⟩,
  ⟨(1160,1192),[3]⟩,
  ⟨(1163,1169),[14]⟩,
  ⟨(1181,1187),[22]⟩,
  ⟨(1652,1736),[19]⟩,
  ⟨(1662,1709),[21]⟩,
  ⟨(1671,1717),[18]⟩,
  ⟨(1689,1735),[25]⟩,
  ⟨(1691,1779),[11]⟩,
  ⟨(1700,1736),[15]⟩,
  ⟨(1709,1710),[17]⟩,
  ⟨(1710,1760),[10]⟩,
  ⟨(1731,1734),[2]⟩,
  ⟨(1738,1777),[16]⟩,
  ⟨(1768,1781),[12]⟩,
  ⟨(1775,1810),[23]⟩,
  ⟨(1789,1803),[4]⟩,
  ⟨(1845,1848),[9]⟩,
  ⟨(1854,1856),[6]⟩,
  ⟨(1877,1912),[8]⟩,
  ⟨(2283,2358),[27]⟩,
  ⟨(2285,2286),[20]⟩,
  ⟨(2318,2346),[26]⟩,
  ⟨(2335,2378),[5]⟩,
  ⟨(2356,2373),[24]⟩,
  ⟨(2391,2423),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1152
