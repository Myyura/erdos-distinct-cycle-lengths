module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1420
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 324), (322, 326), (274, 278), (301, 268), (298, 302), (322, 326), (274, 278), (250, 245), (341, 332), (274, 230), (298, 302), (291, 281)]
def word : Nat → Nat := fun i => (masks0_85[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1121,1180),[11]⟩,
  ⟨(1150,1171),[1]⟩,
  ⟨(1151,1162),[0]⟩,
  ⟨(1160,1192),[3]⟩,
  ⟨(1166,1197),[14]⟩,
  ⟨(1205,1211),[24]⟩,
  ⟨(1652,1736),[19]⟩,
  ⟨(1662,1709),[21]⟩,
  ⟨(1700,1736),[15]⟩,
  ⟨(1705,1714),[18]⟩,
  ⟨(1709,1710),[17]⟩,
  ⟨(1710,1760),[10]⟩,
  ⟨(1713,1759),[26]⟩,
  ⟨(1715,1803),[13]⟩,
  ⟨(1731,1765),[2]⟩,
  ⟨(1741,1743),[16]⟩,
  ⟨(1751,1786),[22]⟩,
  ⟨(1755,1806),[4]⟩,
  ⟨(1768,1781),[12]⟩,
  ⟨(1821,1824),[7]⟩,
  ⟨(1854,1856),[6]⟩,
  ⟨(1877,1912),[8]⟩,
  ⟨(2251,2289),[20]⟩,
  ⟨(2259,2334),[25]⟩,
  ⟨(2308,2373),[27]⟩,
  ⟨(2346,2366),[23]⟩,
  ⟨(2369,2375),[5]⟩,
  ⟨(2415,2447),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1420
