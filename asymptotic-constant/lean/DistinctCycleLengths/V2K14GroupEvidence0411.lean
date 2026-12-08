module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R411
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 279), (304, 304), (296, 296), (329, 328), (289, 288), (351, 348), (347, 351), (325, 321), (277, 276), (269, 265), (314, 312), (343, 347)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1183,1185),[1]⟩,
  ⟨(1213,1218),[26]⟩,
  ⟨(1213,1220),[3]⟩,
  ⟨(1238,1239),[8]⟩,
  ⟨(1489,1497),[18]⟩,
  ⟨(1527,1530),[7]⟩,
  ⟨(1553,1561),[0]⟩,
  ⟨(1580,1587),[14]⟩,
  ⟨(1597,1608),[16]⟩,
  ⟨(1604,1610),[2, 25]⟩,
  ⟨(1623,1624),[6]⟩,
  ⟨(1788,1797),[5]⟩,
  ⟨(1845,1846),[10]⟩,
  ⟨(1896,1900),[22]⟩,
  ⟨(1900,1902),[19]⟩,
  ⟨(2072,2077),[27]⟩,
  ⟨(2114,2126),[20]⟩,
  ⟨(2121,2128),[28]⟩,
  ⟨(2151,2155),[11]⟩,
  ⟨(2155,2156),[9]⟩,
  ⟨(2163,2167),[23]⟩,
  ⟨(2168,2176),[12]⟩,
  ⟨(2181,2182),[4]⟩,
  ⟨(2451,2457),[13]⟩,
  ⟨(2471,2477),[24]⟩,
  ⟨(2507,2509),[21]⟩,
  ⟨(2582,2583),[17]⟩,
  ⟨(2583,2584),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R411
