module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R716
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 333), (273, 273), (287, 287), (315, 317), (286, 287), (351, 352), (284, 284), (333, 333), (269, 270), (325, 325), (334, 332), (323, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1193,1196),[8]⟩,
  ⟨(1211,1212),[26]⟩,
  ⟨(1224,1225),[1]⟩,
  ⟨(1236,1237),[3]⟩,
  ⟨(1486,1491),[7]⟩,
  ⟨(1498,1501),[2]⟩,
  ⟨(1511,1513),[0]⟩,
  ⟨(1591,1595),[18]⟩,
  ⟨(1603,1608),[14]⟩,
  ⟨(1609,1610),[25]⟩,
  ⟨(1615,1617),[6]⟩,
  ⟨(1619,1621),[16]⟩,
  ⟨(1797,1799),[22]⟩,
  ⟨(1845,1847),[10]⟩,
  ⟨(1866,1868),[19]⟩,
  ⟨(1914,1916),[5]⟩,
  ⟨(2048,2050),[9]⟩,
  ⟨(2142,2144),[28]⟩,
  ⟨(2148,2154),[11]⟩,
  ⟨(2153,2154),[20]⟩,
  ⟨(2154,2157),[27]⟩,
  ⟨(2164,2167),[12]⟩,
  ⟨(2166,2170),[23]⟩,
  ⟨(2173,2176),[4]⟩,
  ⟨(2452,2455),[15]⟩,
  ⟨(2475,2478),[24]⟩,
  ⟨(2518,2519),[21]⟩,
  ⟨(2535,2538),[13]⟩,
  ⟨(2558,2560),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R716
