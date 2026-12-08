module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R817
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 274), (269, 270), (293, 294), (307, 303), (293, 294), (297, 301), (293, 294), (331, 327), (257, 262), (269, 270), (300, 300), (269, 270), (269, 270), (301, 302), (269, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1127),[0]⟩,
  ⟨(1124,1128),[6]⟩,
  ⟨(1158,1161),[28]⟩,
  ⟨(1159,1162),[12]⟩,
  ⟨(1194,1200),[3]⟩,
  ⟨(1408,1412),[25]⟩,
  ⟨(1415,1418),[26]⟩,
  ⟨(1654,1667),[7]⟩,
  ⟨(1696,1701),[32]⟩,
  ⟨(1697,1702),[18]⟩,
  ⟨(1760,1764),[29]⟩,
  ⟨(1768,1773),[15]⟩,
  ⟨(1937,1943),[27, 35]⟩,
  ⟨(1959,1973),[4]⟩,
  ⟨(1964,1969),[47, 50]⟩,
  ⟨(1967,1974),[5, 11]⟩,
  ⟨(1986,1999),[16, 24]⟩,
  ⟨(1994,2000),[17]⟩,
  ⟨(2001,2006),[30, 34]⟩,
  ⟨(2028,2032),[40, 42, 46, 49]⟩,
  ⟨(2035,2039),[1]⟩,
  ⟨(2040,2043),[2, 9]⟩,
  ⟨(2066,2070),[21]⟩,
  ⟨(2227,2241),[19]⟩,
  ⟨(2269,2275),[44]⟩,
  ⟨(2298,2304),[33, 36]⟩,
  ⟨(2308,2311),[22]⟩,
  ⟨(2523,2531),[31, 38]⟩,
  ⟨(2545,2561),[10]⟩,
  ⟨(2550,2557),[41, 43]⟩,
  ⟨(2587,2594),[37]⟩,
  ⟨(2621,2627),[8]⟩,
  ⟨(2648,2653),[13, 20]⟩,
  ⟨(2654,2656),[14]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R817
