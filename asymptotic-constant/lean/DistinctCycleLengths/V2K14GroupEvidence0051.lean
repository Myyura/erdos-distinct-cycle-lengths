module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R51
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(156, 156), (154, 153), (160, 158), (158, 157), (124, 124), (144, 148), (164, 168), (162, 161), (156, 154), (130, 133), (148, 144), (186, 185)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1154,1164),[1]⟩,
  ⟨(1176,1184),[3]⟩,
  ⟨(1224,1232),[26]⟩,
  ⟨(1240,1248),[8]⟩,
  ⟨(1468,1472),[16]⟩,
  ⟨(1530,1532),[18]⟩,
  ⟨(1544,1556),[6]⟩,
  ⟨(1548,1550),[14]⟩,
  ⟨(1580,1582),[0]⟩,
  ⟨(1584,1592),[25]⟩,
  ⟨(1586,1588),[7]⟩,
  ⟨(1616,1624),[2]⟩,
  ⟨(1724,1726),[5]⟩,
  ⟨(1848,1856),[19]⟩,
  ⟨(1880,1884),[22]⟩,
  ⟨(1898,1916),[10]⟩,
  ⟨(2048,2056),[12]⟩,
  ⟨(2060,2072),[20]⟩,
  ⟨(2116,2128),[9]⟩,
  ⟨(2116,2134),[4]⟩,
  ⟨(2124,2138),[11]⟩,
  ⟨(2142,2148),[27]⟩,
  ⟨(2162,2164),[23]⟩,
  ⟨(2176,2192),[28]⟩,
  ⟨(2426,2428),[24]⟩,
  ⟨(2470,2476),[13]⟩,
  ⟨(2504,2508),[15]⟩,
  ⟨(2514,2516),[21]⟩,
  ⟨(2554,2556),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R51
