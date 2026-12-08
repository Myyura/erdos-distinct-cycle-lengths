module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R265
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(339, 340), (278, 279), (274, 273), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (272, 270), (365, 366), (278, 279), (278, 279)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1116),[1, 15]⟩,
  ⟨(1162,1163),[6]⟩,
  ⟨(1173,1177),[14]⟩,
  ⟨(1193,1194),[13]⟩,
  ⟨(1195,1197),[3]⟩,
  ⟨(1658,1659),[9, 22, 23]⟩,
  ⟨(1668,1674),[17]⟩,
  ⟨(1719,1720),[8]⟩,
  ⟨(1729,1735),[0, 2, 16]⟩,
  ⟨(1749,1752),[11, 25, 27]⟩,
  ⟨(1751,1755),[19]⟩,
  ⟨(1810,1813),[10]⟩,
  ⟨(1812,1816),[4, 5, 18]⟩,
  ⟨(2214,2217),[7]⟩,
  ⟨(2275,2278),[24]⟩,
  ⟨(2307,2313),[21]⟩,
  ⟨(2366,2371),[12, 26]⟩,
  ⟨(2368,2374),[20]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R265
