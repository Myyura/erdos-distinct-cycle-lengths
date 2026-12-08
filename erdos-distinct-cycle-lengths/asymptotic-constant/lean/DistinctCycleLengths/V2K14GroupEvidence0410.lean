module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R410
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 279), (304, 304), (296, 296), (329, 328), (289, 288), (352, 349), (346, 350), (326, 322), (277, 276), (270, 266), (315, 313), (342, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1186),[1]⟩,
  ⟨(1214,1219),[26]⟩,
  ⟨(1215,1222),[3]⟩,
  ⟨(1237,1238),[8]⟩,
  ⟨(1491,1499),[18]⟩,
  ⟨(1526,1529),[7]⟩,
  ⟨(1551,1559),[0]⟩,
  ⟨(1582,1589),[14]⟩,
  ⟨(1600,1611),[16]⟩,
  ⟨(1603,1609),[2]⟩,
  ⟨(1606,1612),[25]⟩,
  ⟨(1624,1625),[6]⟩,
  ⟨(1791,1800),[5]⟩,
  ⟨(1845,1846),[10]⟩,
  ⟨(1897,1901),[22]⟩,
  ⟨(1900,1902),[19]⟩,
  ⟨(2073,2078),[27]⟩,
  ⟨(2117,2129),[20]⟩,
  ⟨(2123,2130),[28]⟩,
  ⟨(2152,2156),[11]⟩,
  ⟨(2155,2156),[9]⟩,
  ⟨(2164,2168),[23]⟩,
  ⟨(2170,2178),[12]⟩,
  ⟨(2181,2182),[4]⟩,
  ⟨(2453,2459),[13]⟩,
  ⟨(2473,2479),[24]⟩,
  ⟨(2508,2510),[21]⟩,
  ⟨(2583,2584),[15, 17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R410
