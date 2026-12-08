module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1393
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(162, 166), (138, 136), (144, 148), (170, 168), (168, 165), (160, 164), (146, 132), (164, 161), (124, 140), (164, 166), (148, 146), (140, 140)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1198),[26]⟩,
  ⟨(1204,1226),[8]⟩,
  ⟨(1212,1228),[3]⟩,
  ⟨(1226,1232),[1]⟩,
  ⟨(1404,1432),[2]⟩,
  ⟨(1472,1502),[25]⟩,
  ⟨(1492,1508),[7]⟩,
  ⟨(1496,1516),[6]⟩,
  ⟨(1502,1520),[0]⟩,
  ⟨(1588,1590),[14]⟩,
  ⟨(1608,1618),[18]⟩,
  ⟨(1608,1620),[16]⟩,
  ⟨(1752,1762),[22]⟩,
  ⟨(1764,1792),[10]⟩,
  ⟨(1864,1904),[19]⟩,
  ⟨(1892,1910),[5]⟩,
  ⟨(2044,2074),[28]⟩,
  ⟨(2070,2076),[9]⟩,
  ⟨(2112,2144),[23]⟩,
  ⟨(2128,2144),[11]⟩,
  ⟨(2132,2172),[27]⟩,
  ⟨(2138,2156),[4]⟩,
  ⟨(2160,2162),[12]⟩,
  ⟨(2180,2192),[20]⟩,
  ⟨(2424,2476),[13]⟩,
  ⟨(2428,2460),[15]⟩,
  ⟨(2430,2464),[21]⟩,
  ⟨(2432,2444),[24]⟩,
  ⟨(2450,2468),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1393
