module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R746
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 298), (277, 276), (319, 317), (296, 295), (305, 306), (302, 305), (351, 353), (269, 268), (294, 297), (289, 290), (327, 329), (351, 351)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1187,1188),[3]⟩,
  ⟨(1203,1208),[26]⟩,
  ⟨(1206,1209),[1]⟩,
  ⟨(1246,1249),[8]⟩,
  ⟨(1441,1442),[14]⟩,
  ⟨(1468,1470),[18]⟩,
  ⟨(1499,1503),[16]⟩,
  ⟨(1543,1550),[25]⟩,
  ⟨(1557,1560),[7]⟩,
  ⟨(1620,1628),[6]⟩,
  ⟨(1623,1625),[0]⟩,
  ⟨(1625,1626),[2]⟩,
  ⟨(1812,1816),[22]⟩,
  ⟨(1839,1845),[5]⟩,
  ⟨(1842,1846),[10]⟩,
  ⟨(1861,1863),[19]⟩,
  ⟨(2081,2082),[20]⟩,
  ⟨(2095,2101),[23]⟩,
  ⟨(2106,2114),[11]⟩,
  ⟨(2124,2127),[27]⟩,
  ⟨(2126,2128),[28]⟩,
  ⟨(2164,2175),[12]⟩,
  ⟨(2169,2173),[9]⟩,
  ⟨(2172,2179),[4]⟩,
  ⟨(2457,2460),[21]⟩,
  ⟨(2464,2473),[24]⟩,
  ⟨(2470,2471),[15]⟩,
  ⟨(2475,2482),[13]⟩,
  ⟨(2512,2516),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R746
