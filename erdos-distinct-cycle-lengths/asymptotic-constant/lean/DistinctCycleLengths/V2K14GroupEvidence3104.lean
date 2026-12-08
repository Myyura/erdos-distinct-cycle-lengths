module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3104
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(218, 228), (364, 344), (364, 368), (364, 368), (364, 368), (333, 332), (365, 364), (194, 216), (376, 380), (376, 356), (333, 332), (333, 332), (365, 364)]
def word : Nat → Nat := fun i => (masks0_109[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1028,1031),[1, 6]⟩,
  ⟨(1092,1104),[7, 12]⟩,
  ⟨(1140,1156),[21]⟩,
  ⟨(1392,1396),[4]⟩,
  ⟨(1512,1516),[26]⟩,
  ⟨(1516,1560),[31]⟩,
  ⟨(1612,1616),[39]⟩,
  ⟨(1612,1628),[3]⟩,
  ⟨(1676,1680),[37]⟩,
  ⟨(1676,1692),[0]⟩,
  ⟨(1892,1916),[36]⟩,
  ⟨(1948,1964),[29]⟩,
  ⟨(1964,1996),[34]⟩,
  ⟨(1977,1980),[38, 40]⟩,
  ⟨(1977,1992),[2, 5]⟩,
  ⟨(1984,1988),[10, 15]⟩,
  ⟨(2012,2028),[27]⟩,
  ⟨(2028,2060),[32]⟩,
  ⟨(2048,2052),[8, 13]⟩,
  ⟨(2312,2329),[28, 30]⟩,
  ⟨(2316,2328),[24]⟩,
  ⟨(2329,2360),[33, 35]⟩,
  ⟨(2340,2364),[19]⟩,
  ⟨(2348,2353),[9, 11, 14, 16]⟩,
  ⟨(2380,2392),[22]⟩,
  ⟨(2404,2428),[17]⟩,
  ⟨(2681,2692),[23, 25]⟩,
  ⟨(2704,2729),[18, 20]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 41 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 41 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3104
