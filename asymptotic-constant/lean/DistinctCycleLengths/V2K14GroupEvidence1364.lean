module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1364
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(287, 279), (338, 336), (328, 331), (328, 336), (333, 341), (323, 326), (309, 312), (282, 279), (295, 298), (263, 255), (333, 336), (287, 279)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1163),[26]⟩,
  ⟨(1182,1192),[6]⟩,
  ⟨(1230,1235),[0, 15]⟩,
  ⟨(1547,1556),[7]⟩,
  ⟨(1552,1556),[22]⟩,
  ⟨(1552,1566),[8, 13]⟩,
  ⟨(1560,1561),[3]⟩,
  ⟨(1599,1618),[17]⟩,
  ⟨(1608,1609),[2]⟩,
  ⟨(1614,1618),[1]⟩,
  ⟨(1829,1830),[25]⟩,
  ⟨(1830,1834),[11]⟩,
  ⟨(1853,1854),[5]⟩,
  ⟨(1896,1902),[16]⟩,
  ⟨(2114,2121),[14]⟩,
  ⟨(2114,2126),[28]⟩,
  ⟨(2118,2120),[19]⟩,
  ⟨(2124,2131),[23, 27]⟩,
  ⟨(2125,2128),[20]⟩,
  ⟨(2128,2140),[4]⟩,
  ⟨(2166,2168),[18]⟩,
  ⟨(2490,2502),[24]⟩,
  ⟨(2495,2502),[12]⟩,
  ⟨(2500,2502),[10]⟩,
  ⟨(2514,2526),[21]⟩,
  ⟨(2587,2616),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1364
