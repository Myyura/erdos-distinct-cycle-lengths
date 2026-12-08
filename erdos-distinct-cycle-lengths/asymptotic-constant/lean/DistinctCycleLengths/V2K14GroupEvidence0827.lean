module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R827
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 316), (334, 334), (339, 340), (326, 326), (260, 260), (291, 292), (302, 302), (292, 292), (307, 308), (289, 290), (310, 310), (304, 304)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1190,1192),[26]⟩,
  ⟨(1197,1198),[8]⟩,
  ⟨(1219,1220),[1]⟩,
  ⟨(1253,1256),[3]⟩,
  ⟨(1479,1480),[16]⟩,
  ⟨(1496,1498),[6]⟩,
  ⟨(1504,1506),[25]⟩,
  ⟨(1520,1522),[0]⟩,
  ⟨(1558,1560),[14]⟩,
  ⟨(1561,1564),[18]⟩,
  ⟨(1589,1590),[2]⟩,
  ⟨(1589,1592),[7]⟩,
  ⟨(1773,1774),[19]⟩,
  ⟨(1804,1808),[5]⟩,
  ⟨(1865,1868),[22]⟩,
  ⟨(1896,1898),[10]⟩,
  ⟨(2085,2088),[12]⟩,
  ⟨(2095,2098),[4]⟩,
  ⟨(2103,2106),[23]⟩,
  ⟨(2106,2110),[27]⟩,
  ⟨(2150,2152),[20]⟩,
  ⟨(2164,2168),[11]⟩,
  ⟨(2175,2178),[28]⟩,
  ⟨(2178,2180),[9]⟩,
  ⟨(2416,2420),[24]⟩,
  ⟨(2448,2450),[15]⟩,
  ⟨(2472,2474),[21]⟩,
  ⟨(2479,2482),[17]⟩,
  ⟨(2481,2486),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R827
