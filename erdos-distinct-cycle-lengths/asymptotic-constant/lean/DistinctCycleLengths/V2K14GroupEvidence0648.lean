module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R648
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(324, 326), (268, 268), (347, 347), (308, 310), (280, 281), (280, 281), (344, 344), (264, 264), (264, 265), (320, 320), (331, 329), (319, 318)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1171,1174),[8]⟩,
  ⟨(1192,1193),[26]⟩,
  ⟨(1203,1204),[1]⟩,
  ⟨(1215,1216),[3]⟩,
  ⟨(1444,1449),[14]⟩,
  ⟨(1457,1458),[25]⟩,
  ⟨(1463,1465),[16]⟩,
  ⟨(1563,1567),[18]⟩,
  ⟨(1587,1592),[7]⟩,
  ⟨(1592,1594),[6]⟩,
  ⟨(1606,1609),[2]⟩,
  ⟨(1614,1616),[0]⟩,
  ⟨(1767,1769),[22]⟩,
  ⟨(1814,1816),[10]⟩,
  ⟨(1835,1837),[19]⟩,
  ⟨(1882,1884),[5]⟩,
  ⟨(1999,2003),[23]⟩,
  ⟨(2108,2114),[11]⟩,
  ⟨(2111,2113),[28]⟩,
  ⟨(2118,2119),[20]⟩,
  ⟨(2118,2121),[27]⟩,
  ⟨(2127,2130),[12]⟩,
  ⟨(2135,2138),[4]⟩,
  ⟨(2142,2144),[9]⟩,
  ⟨(2410,2413),[15]⟩,
  ⟨(2434,2437),[24]⟩,
  ⟨(2478,2479),[21]⟩,
  ⟨(2493,2496),[13]⟩,
  ⟨(2517,2519),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R648
