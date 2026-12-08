module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R747
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 298), (277, 276), (319, 316), (296, 295), (305, 306), (301, 305), (351, 353), (269, 268), (294, 297), (289, 290), (327, 330), (351, 351)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1187),[3]⟩,
  ⟨(1203,1208),[26]⟩,
  ⟨(1206,1210),[1]⟩,
  ⟨(1246,1249),[8]⟩,
  ⟨(1440,1442),[14]⟩,
  ⟨(1467,1470),[18]⟩,
  ⟨(1498,1504),[16]⟩,
  ⟨(1542,1551),[25]⟩,
  ⟨(1557,1559),[7]⟩,
  ⟨(1619,1629),[6]⟩,
  ⟨(1623,1624),[0]⟩,
  ⟨(1625,1626),[2]⟩,
  ⟨(1811,1815),[22]⟩,
  ⟨(1838,1845),[5]⟩,
  ⟨(1842,1847),[10]⟩,
  ⟨(1861,1863),[19]⟩,
  ⟨(2081,2082),[20]⟩,
  ⟨(2094,2101),[23]⟩,
  ⟨(2105,2114),[11]⟩,
  ⟨(2124,2126),[27]⟩,
  ⟨(2126,2128),[28]⟩,
  ⟨(2163,2176),[12]⟩,
  ⟨(2169,2173),[9]⟩,
  ⟨(2171,2179),[4]⟩,
  ⟨(2457,2461),[21]⟩,
  ⟨(2463,2473),[24]⟩,
  ⟨(2469,2470),[15]⟩,
  ⟨(2474,2482),[13]⟩,
  ⟨(2511,2516),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R747
