module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1119
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(136, 136), (140, 129), (168, 170), (164, 149), (124, 135), (132, 153), (152, 148), (176, 150), (160, 145), (158, 166), (156, 158), (164, 188)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1208),[9]⟩,
  ⟨(1184,1258),[0]⟩,
  ⟨(1192,1240),[22]⟩,
  ⟨(1196,1236),[3]⟩,
  ⟨(1412,1416),[1]⟩,
  ⟨(1414,1504),[7]⟩,
  ⟨(1434,1496),[14]⟩,
  ⟨(1524,1626),[6]⟩,
  ⟨(1542,1604),[18]⟩,
  ⟨(1560,1586),[2]⟩,
  ⟨(1572,1576),[19]⟩,
  ⟨(1614,1628),[28]⟩,
  ⟨(1708,1814),[4]⟩,
  ⟨(1786,1808),[16]⟩,
  ⟨(1816,1908),[25]⟩,
  ⟨(1892,1896),[10]⟩,
  ⟨(2012,2048),[23]⟩,
  ⟨(2052,2132),[5]⟩,
  ⟨(2108,2168),[12]⟩,
  ⟨(2120,2156),[27]⟩,
  ⟨(2128,2144),[8]⟩,
  ⟨(2134,2140),[11]⟩,
  ⟨(2136,2148),[15]⟩,
  ⟨(2186,2192),[24]⟩,
  ⟨(2394,2420),[26]⟩,
  ⟨(2410,2476),[20]⟩,
  ⟨(2420,2448),[13]⟩,
  ⟨(2448,2492),[21]⟩,
  ⟨(2496,2504),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1119
