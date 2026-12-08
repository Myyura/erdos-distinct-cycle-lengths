module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1037
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 282), (300, 318), (286, 286), (266, 266), (308, 289), (327, 327), (324, 305), (306, 307), (290, 291), (306, 307), (332, 332), (347, 347)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1193,1211),[8]⟩,
  ⟨(1210,1226),[26]⟩,
  ⟨(1219,1238),[3]⟩,
  ⟨(1221,1222),[1]⟩,
  ⟨(1430,1448),[7]⟩,
  ⟨(1446,1448),[18]⟩,
  ⟨(1481,1500),[14]⟩,
  ⟨(1509,1547),[0]⟩,
  ⟨(1521,1539),[16]⟩,
  ⟨(1588,1589),[2]⟩,
  ⟨(1602,1604),[25]⟩,
  ⟨(1618,1636),[6]⟩,
  ⟨(1817,1836),[10]⟩,
  ⟨(1821,1857),[19]⟩,
  ⟨(1823,1841),[5]⟩,
  ⟨(1833,1834),[22]⟩,
  ⟨(2087,2106),[9]⟩,
  ⟨(2095,2096),[11]⟩,
  ⟨(2104,2105),[20]⟩,
  ⟨(2109,2125),[27]⟩,
  ⟨(2117,2153),[12]⟩,
  ⟨(2160,2161),[23]⟩,
  ⟨(2167,2188),[28]⟩,
  ⟨(2175,2194),[4]⟩,
  ⟨(2419,2455),[24]⟩,
  ⟨(2436,2438),[13]⟩,
  ⟨(2445,2464),[15]⟩,
  ⟨(2452,2470),[17]⟩,
  ⟨(2463,2464),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1037
