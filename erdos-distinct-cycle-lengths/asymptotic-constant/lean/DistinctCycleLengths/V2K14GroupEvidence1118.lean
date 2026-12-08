module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1118
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(136, 136), (140, 129), (168, 164), (164, 149), (124, 135), (138, 153), (152, 148), (176, 150), (154, 151), (164, 166), (156, 158), (164, 188)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1246),[0]⟩,
  ⟨(1186,1196),[9]⟩,
  ⟨(1204,1240),[22]⟩,
  ⟨(1220,1224),[3]⟩,
  ⟨(1412,1416),[1]⟩,
  ⟨(1426,1492),[7]⟩,
  ⟨(1434,1508),[14]⟩,
  ⟨(1530,1616),[18]⟩,
  ⟨(1548,1626),[6]⟩,
  ⟨(1560,1574),[2]⟩,
  ⟨(1576,1584),[19]⟩,
  ⟨(1626,1628),[28]⟩,
  ⟨(1732,1814),[4]⟩,
  ⟨(1786,1820),[16]⟩,
  ⟨(1816,1908),[25]⟩,
  ⟨(1884,1892),[10]⟩,
  ⟨(2024,2048),[23]⟩,
  ⟨(2076,2120),[5]⟩,
  ⟨(2120,2156),[27]⟩,
  ⟨(2120,2180),[12]⟩,
  ⟨(2128,2132),[8]⟩,
  ⟨(2134,2152),[11]⟩,
  ⟨(2136,2148),[15]⟩,
  ⟨(2186,2192),[24]⟩,
  ⟨(2398,2488),[20]⟩,
  ⟨(2406,2420),[26]⟩,
  ⟨(2432,2460),[13]⟩,
  ⟨(2448,2504),[21]⟩,
  ⟨(2492,2508),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1118
