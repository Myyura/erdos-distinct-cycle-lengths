module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1252
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 296), (326, 327), (283, 307), (252, 228), (304, 308), (283, 287), (286, 283), (312, 309), (314, 310), (239, 216), (393, 368), (307, 309)]
def word : Nat → Nat := fun i => (masks0_83[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1131,1137),[3]⟩,
  ⟨(1159,1160),[14]⟩,
  ⟨(1163,1220),[0]⟩,
  ⟨(1187,1235),[1]⟩,
  ⟨(1189,1195),[22]⟩,
  ⟨(1203,1253),[13]⟩,
  ⟨(1638,1643),[18]⟩,
  ⟨(1640,1643),[10]⟩,
  ⟨(1654,1702),[11]⟩,
  ⟨(1657,1697),[19]⟩,
  ⟨(1728,1743),[4]⟩,
  ⟨(1730,1731),[6]⟩,
  ⟨(1752,1760),[25]⟩,
  ⟨(1772,1820),[21]⟩,
  ⟨(1784,1788),[15]⟩,
  ⟨(1790,1791),[2]⟩,
  ⟨(1802,1805),[12]⟩,
  ⟨(1810,1858),[23]⟩,
  ⟨(1889,1896),[8]⟩,
  ⟨(1890,1891),[16]⟩,
  ⟨(1903,1907),[17]⟩,
  ⟨(1906,1908),[9]⟩,
  ⟨(2314,2355),[5]⟩,
  ⟨(2355,2359),[7]⟩,
  ⟨(2357,2358),[26]⟩,
  ⟨(2369,2374),[20]⟩,
  ⟨(2373,2423),[27]⟩,
  ⟨(2413,2414),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1252
