module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1061
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(287, 279), (333, 336), (333, 336), (333, 336), (333, 336), (333, 336), (309, 312), (287, 279), (285, 288), (263, 255), (333, 336), (287, 279)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1168),[26]⟩,
  ⟨(1182,1192),[6]⟩,
  ⟨(1230,1240),[0, 15]⟩,
  ⟨(1547,1551),[7, 8, 13, 22]⟩,
  ⟨(1571,1575),[3]⟩,
  ⟨(1619,1623),[1, 2, 17]⟩,
  ⟨(1830,1834),[11, 25]⟩,
  ⟨(1854,1858),[5]⟩,
  ⟨(1902,1906),[16]⟩,
  ⟨(2109,2121),[14, 23, 27, 28]⟩,
  ⟨(2133,2145),[4, 19, 20]⟩,
  ⟨(2181,2193),[18]⟩,
  ⟨(2500,2502),[10, 12, 24]⟩,
  ⟨(2524,2526),[21]⟩,
  ⟨(2592,2616),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1061
