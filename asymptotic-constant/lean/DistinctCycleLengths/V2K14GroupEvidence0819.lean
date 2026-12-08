module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R819
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 274), (269, 270), (293, 294), (311, 303), (293, 294), (293, 301), (293, 294), (335, 327), (253, 262), (269, 270), (301, 300), (269, 270), (269, 270), (301, 302), (269, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1127),[0]⟩,
  ⟨(1124,1128),[6]⟩,
  ⟨(1158,1161),[28]⟩,
  ⟨(1160,1162),[12]⟩,
  ⟨(1194,1208),[3]⟩,
  ⟨(1409,1412),[25]⟩,
  ⟨(1415,1418),[26]⟩,
  ⟨(1646,1667),[7]⟩,
  ⟨(1696,1701),[32]⟩,
  ⟨(1698,1702),[18]⟩,
  ⟨(1760,1764),[29]⟩,
  ⟨(1768,1782),[15]⟩,
  ⟨(1937,1943),[27, 35]⟩,
  ⟨(1951,1973),[4]⟩,
  ⟨(1965,1969),[47, 50]⟩,
  ⟨(1967,1974),[5, 11]⟩,
  ⟨(1979,1999),[16, 24]⟩,
  ⟨(1995,2000),[17]⟩,
  ⟨(2001,2006),[30, 34]⟩,
  ⟨(2029,2032),[40, 42, 46, 49]⟩,
  ⟨(2035,2039),[1]⟩,
  ⟨(2040,2051),[2, 9]⟩,
  ⟨(2066,2079),[21]⟩,
  ⟨(2220,2241),[19]⟩,
  ⟨(2270,2275),[44]⟩,
  ⟨(2298,2304),[33, 36]⟩,
  ⟨(2308,2320),[22]⟩,
  ⟨(2523,2531),[31, 38]⟩,
  ⟨(2537,2561),[10]⟩,
  ⟨(2551,2557),[41, 43]⟩,
  ⟨(2587,2594),[37]⟩,
  ⟨(2621,2627),[8]⟩,
  ⟨(2649,2653),[13, 20]⟩,
  ⟨(2654,2665),[14]⟩,
  ⟨(2808,2815),[51]⟩,
  ⟨(2836,2844),[39]⟩,
  ⟨(2842,2847),[23]⟩,
  ⟨(2872,2878),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R819
