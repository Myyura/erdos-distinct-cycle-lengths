module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1017
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(324, 332), (276, 272), (283, 296), (340, 336), (336, 330), (325, 328), (280, 276), (330, 344), (260, 268), (328, 332), (296, 292), (280, 280)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1220),[26]⟩,
  ⟨(1212,1228),[3]⟩,
  ⟨(1214,1216),[8]⟩,
  ⟨(1226,1232),[1]⟩,
  ⟨(1415,1416),[2]⟩,
  ⟨(1487,1508),[7]⟩,
  ⟨(1491,1512),[25]⟩,
  ⟨(1503,1514),[0]⟩,
  ⟨(1508,1509),[6]⟩,
  ⟨(1595,1612),[14]⟩,
  ⟨(1605,1640),[18]⟩,
  ⟨(1627,1630),[16]⟩,
  ⟨(1754,1784),[22]⟩,
  ⟨(1776,1780),[10]⟩,
  ⟨(1892,1910),[5]⟩,
  ⟨(1894,1898),[19]⟩,
  ⟨(2053,2084),[28]⟩,
  ⟨(2070,2071),[9]⟩,
  ⟨(2131,2154),[23]⟩,
  ⟨(2133,2144),[11]⟩,
  ⟨(2141,2182),[27]⟩,
  ⟨(2149,2150),[4]⟩,
  ⟨(2162,2165),[12]⟩,
  ⟨(2189,2202),[20]⟩,
  ⟨(2434,2466),[24]⟩,
  ⟨(2436,2464),[13]⟩,
  ⟨(2450,2462),[15]⟩,
  ⟨(2454,2464),[21]⟩,
  ⟨(2458,2484),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1017
