module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1189
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(341, 346), (240, 258), (252, 234), (348, 331), (336, 331), (324, 331), (324, 331), (289, 292), (329, 312), (284, 287), (324, 331), (289, 292)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1203,1218),[0]⟩,
  ⟨(1218,1227),[15]⟩,
  ⟨(1221,1241),[6]⟩,
  ⟨(1222,1226),[26]⟩,
  ⟨(1424,1441),[3]⟩,
  ⟨(1427,1434),[22]⟩,
  ⟨(1429,1446),[2]⟩,
  ⟨(1554,1594),[7]⟩,
  ⟨(1565,1597),[1]⟩,
  ⟨(1592,1621),[13]⟩,
  ⟨(1597,1626),[8]⟩,
  ⟨(1616,1621),[17]⟩,
  ⟨(1738,1754),[16]⟩,
  ⟨(1860,1861),[5]⟩,
  ⟨(1865,1866),[11]⟩,
  ⟨(1879,1889),[25]⟩,
  ⟨(2006,2007),[28]⟩,
  ⟨(2133,2167),[14]⟩,
  ⟨(2138,2176),[4]⟩,
  ⟨(2143,2157),[27]⟩,
  ⟨(2148,2162),[23]⟩,
  ⟨(2152,2162),[19]⟩,
  ⟨(2157,2167),[18]⟩,
  ⟨(2194,2195),[20]⟩,
  ⟨(2376,2402),[12]⟩,
  ⟨(2395,2397),[21]⟩,
  ⟨(2459,2477),[9]⟩,
  ⟨(2508,2519),[24]⟩,
  ⟨(2519,2532),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1189
