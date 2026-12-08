module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1055
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(352, 353), (340, 329), (352, 353), (292, 293), (316, 293), (256, 293), (292, 293), (316, 293), (292, 293), (292, 293), (292, 293), (292, 293), (292, 293), (268, 293), (268, 293)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1400,1465),[13, 44]⟩,
  ⟨(1436,1465),[6, 18]⟩,
  ⟨(1465,1484),[40, 50]⟩,
  ⟨(1532,1561),[7, 29]⟩,
  ⟨(1561,1568),[0, 1]⟩,
  ⟨(1585,1604),[3, 15]⟩,
  ⟨(1704,1758),[56]⟩,
  ⟨(1716,1758),[8, 31]⟩,
  ⟨(1758,1800),[19]⟩,
  ⟨(1836,1854),[5, 16]⟩,
  ⟨(1848,1854),[11, 43]⟩,
  ⟨(1872,1878),[2, 36]⟩,
  ⟨(2300,2344),[27, 48]⟩,
  ⟨(2336,2344),[39]⟩,
  ⟨(2384,2440),[14, 46]⟩,
  ⟨(2408,2464),[22]⟩,
  ⟨(2420,2440),[41, 51]⟩,
  ⟨(2420,2464),[9, 30]⟩,
  ⟨(2432,2440),[23, 33]⟩,
  ⟨(2440,2468),[4, 17]⟩,
  ⟨(2464,2504),[53]⟩,
  ⟨(2616,2637),[25, 34]⟩,
  ⟨(2652,2733),[28, 49]⟩,
  ⟨(2688,2757),[24, 35]⟩,
  ⟨(2700,2733),[10, 32]⟩,
  ⟨(2724,2757),[42, 52]⟩,
  ⟨(2733,2736),[20, 21, 37, 38, 54, 55]⟩,
  ⟨(2733,2748),[26, 47]⟩,
  ⟨(2736,2757),[12, 45]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1055
