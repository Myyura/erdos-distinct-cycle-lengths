module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1253
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 298), (326, 327), (283, 307), (252, 228), (304, 308), (288, 292), (286, 283), (310, 309), (314, 310), (232, 211), (393, 368), (307, 309)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1129,1137),[3]⟩,
  ⟨(1159,1162),[14]⟩,
  ⟨(1165,1222),[0]⟩,
  ⟨(1187,1235),[1]⟩,
  ⟨(1194,1198),[22]⟩,
  ⟨(1198,1246),[13]⟩,
  ⟨(1636,1645),[18]⟩,
  ⟨(1637,1638),[10]⟩,
  ⟨(1649,1695),[11]⟩,
  ⟨(1657,1693),[19]⟩,
  ⟨(1728,1745),[4]⟩,
  ⟨(1737,1738),[6]⟩,
  ⟨(1747,1751),[25]⟩,
  ⟨(1772,1816),[21]⟩,
  ⟨(1782,1788),[15]⟩,
  ⟨(1792,1793),[2]⟩,
  ⟨(1797,1802),[12]⟩,
  ⟨(1815,1861),[23]⟩,
  ⟨(1890,1893),[16]⟩,
  ⟨(1896,1903),[8]⟩,
  ⟨(1903,1905),[17]⟩,
  ⟨(1911,1913),[9]⟩,
  ⟨(2316,2355),[5]⟩,
  ⟨(2350,2355),[26]⟩,
  ⟨(2360,2364),[7]⟩,
  ⟨(2367,2376),[20]⟩,
  ⟨(2368,2414),[27]⟩,
  ⟨(2418,2421),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1253
