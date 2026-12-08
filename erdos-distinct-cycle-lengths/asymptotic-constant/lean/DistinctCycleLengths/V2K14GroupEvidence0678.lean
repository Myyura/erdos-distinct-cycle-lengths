module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R678
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 298), (346, 345), (307, 307), (291, 295), (252, 252), (291, 287), (326, 327), (287, 291), (244, 247), (287, 284), (311, 310), (283, 285)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1150),[22]⟩,
  ⟨(1172,1176),[20]⟩,
  ⟨(1176,1185),[0]⟩,
  ⟨(1179,1180),[3]⟩,
  ⟨(1180,1184),[1]⟩,
  ⟨(1186,1188),[7]⟩,
  ⟨(1648,1650),[11]⟩,
  ⟨(1668,1680),[24]⟩,
  ⟨(1675,1676),[10]⟩,
  ⟨(1696,1705),[23]⟩,
  ⟨(1734,1736),[18]⟩,
  ⟨(1740,1742),[13]⟩,
  ⟨(1750,1757),[8]⟩,
  ⟨(1750,1765),[21]⟩,
  ⟨(1766,1768),[4]⟩,
  ⟨(1774,1779),[2]⟩,
  ⟨(1782,1783),[16]⟩,
  ⟨(1782,1784),[26]⟩,
  ⟨(1836,1843),[14]⟩,
  ⟨(1840,1842),[15]⟩,
  ⟨(1856,1859),[5]⟩,
  ⟨(1858,1860),[6]⟩,
  ⟨(2328,2331),[19]⟩,
  ⟨(2340,2348),[25]⟩,
  ⟨(2344,2355),[27]⟩,
  ⟨(2348,2351),[9]⟩,
  ⟨(2352,2355),[12]⟩,
  ⟨(2368,2372),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R678
