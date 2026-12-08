module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R818
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 274), (269, 270), (293, 294), (315, 303), (293, 294), (289, 301), (293, 294), (339, 327), (249, 262), (269, 270), (301, 300), (269, 270), (269, 270), (301, 302), (269, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1127),[0]⟩,
  ⟨(1124,1128),[6]⟩,
  ⟨(1158,1161),[28]⟩,
  ⟨(1159,1162),[12]⟩,
  ⟨(1194,1216),[3]⟩,
  ⟨(1409,1412),[25]⟩,
  ⟨(1414,1418),[26]⟩,
  ⟨(1638,1667),[7]⟩,
  ⟨(1696,1701),[32]⟩,
  ⟨(1697,1702),[18]⟩,
  ⟨(1760,1764),[29]⟩,
  ⟨(1768,1789),[15]⟩,
  ⟨(1936,1943),[27, 35]⟩,
  ⟨(1942,1973),[4]⟩,
  ⟨(1965,1969),[47, 50]⟩,
  ⟨(1966,1974),[5, 11]⟩,
  ⟨(1971,1999),[16, 24]⟩,
  ⟨(1995,2000),[17]⟩,
  ⟨(2000,2006),[30, 34]⟩,
  ⟨(2029,2032),[40, 42, 46, 49]⟩,
  ⟨(2034,2039),[1]⟩,
  ⟨(2040,2058),[2, 9]⟩,
  ⟨(2066,2087),[21]⟩,
  ⟨(2211,2241),[19]⟩,
  ⟨(2269,2275),[44]⟩,
  ⟨(2298,2304),[33, 36]⟩,
  ⟨(2308,2327),[22]⟩,
  ⟨(2522,2531),[31, 38]⟩,
  ⟨(2528,2561),[10]⟩,
  ⟨(2551,2557),[41, 43]⟩,
  ⟨(2586,2594),[37]⟩,
  ⟨(2620,2627),[8]⟩,
  ⟨(2649,2653),[13, 20]⟩,
  ⟨(2654,2673),[14]⟩,
  ⟨(2807,2815),[51]⟩,
  ⟨(2836,2844),[39]⟩,
  ⟨(2841,2847),[23]⟩,
  ⟨(2871,2878),[45, 48]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R818
