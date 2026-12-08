module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R442
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 307), (343, 342), (307, 307), (252, 252), (308, 307), (279, 275), (303, 307), (299, 303), (329, 330), (252, 255), (278, 275), (289, 291)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1159,1160),[16]⟩,
  ⟨(1169,1179),[26]⟩,
  ⟨(1176,1177),[1]⟩,
  ⟨(1179,1181),[3]⟩,
  ⟨(1192,1196),[7]⟩,
  ⟨(1208,1212),[0]⟩,
  ⟨(1655,1658),[6]⟩,
  ⟨(1671,1672),[5]⟩,
  ⟨(1703,1715),[18]⟩,
  ⟨(1717,1731),[17]⟩,
  ⟨(1730,1733),[13]⟩,
  ⟨(1742,1745),[23]⟩,
  ⟨(1774,1777),[2]⟩,
  ⟨(1775,1777),[4]⟩,
  ⟨(1780,1786),[14]⟩,
  ⟨(1782,1789),[19]⟩,
  ⟨(1784,1794),[8]⟩,
  ⟨(1799,1809),[25]⟩,
  ⟨(1846,1848),[22]⟩,
  ⟨(1849,1852),[10]⟩,
  ⟨(1862,1864),[21]⟩,
  ⟨(1865,1868),[9]⟩,
  ⟨(2337,2340),[24]⟩,
  ⟨(2351,2359),[11]⟩,
  ⟨(2360,2363),[12]⟩,
  ⟨(2368,2371),[27]⟩,
  ⟨(2376,2387),[20]⟩,
  ⟨(2380,2384),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R442
