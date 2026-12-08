module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R447
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 307), (343, 342), (307, 307), (303, 307), (252, 252), (279, 275), (329, 330), (299, 303), (252, 255), (278, 275), (308, 307), (289, 291)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1164),[20]⟩,
  ⟨(1169,1179),[22]⟩,
  ⟨(1176,1177),[3]⟩,
  ⟨(1179,1181),[7]⟩,
  ⟨(1192,1196),[1]⟩,
  ⟨(1203,1212),[0]⟩,
  ⟨(1653,1655),[11]⟩,
  ⟨(1671,1672),[10]⟩,
  ⟨(1703,1715),[24]⟩,
  ⟨(1722,1731),[23]⟩,
  ⟨(1733,1735),[13]⟩,
  ⟨(1740,1742),[18]⟩,
  ⟨(1770,1777),[8]⟩,
  ⟨(1772,1774),[4]⟩,
  ⟨(1785,1786),[16]⟩,
  ⟨(1787,1789),[26]⟩,
  ⟨(1789,1794),[2]⟩,
  ⟨(1794,1809),[21]⟩,
  ⟨(1846,1848),[15]⟩,
  ⟨(1852,1854),[6]⟩,
  ⟨(1857,1864),[14]⟩,
  ⟨(1865,1868),[5]⟩,
  ⟨(2337,2340),[19]⟩,
  ⟨(2356,2359),[9]⟩,
  ⟨(2360,2363),[12]⟩,
  ⟨(2363,2371),[25]⟩,
  ⟨(2376,2387),[27]⟩,
  ⟨(2380,2384),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R447
