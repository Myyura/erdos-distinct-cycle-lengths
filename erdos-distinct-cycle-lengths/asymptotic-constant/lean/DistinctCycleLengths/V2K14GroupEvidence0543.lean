module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R543
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 284), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (291, 294), (271, 269)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1105,1106),[15]⟩,
  ⟨(1112,1116),[3]⟩,
  ⟨(1118,1121),[6, 13, 14]⟩,
  ⟨(1125,1131),[1]⟩,
  ⟨(1661,1664),[11, 19]⟩,
  ⟨(1667,1669),[0, 4]⟩,
  ⟨(1668,1674),[22, 25]⟩,
  ⟨(1674,1679),[9, 10, 17, 18]⟩,
  ⟨(1680,1684),[2, 5]⟩,
  ⟨(1681,1689),[23, 27]⟩,
  ⟨(1687,1694),[8, 16]⟩,
  ⟨(2217,2222),[7]⟩,
  ⟨(2223,2227),[26]⟩,
  ⟨(2230,2237),[21]⟩,
  ⟨(2236,2242),[24]⟩,
  ⟨(2243,2252),[12, 20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R543
