module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1409
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 284), (288, 294), (303, 305), (288, 294), (303, 304), (288, 294), (288, 294), (288, 294), (288, 294), (292, 284), (292, 284), (288, 294), (288, 294), (292, 284), (292, 284)]
def word : Nat → Nat := fun i => (masks0_139[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1156,1160),[0, 2, 27, 42]⟩,
  ⟨(1177,1190),[28]⟩,
  ⟨(1455,1480),[7]⟩,
  ⟨(1455,1481),[3]⟩,
  ⟨(1736,1744),[1, 26, 41]⟩,
  ⟨(1765,1766),[14, 29]⟩,
  ⟨(2039,2048),[8, 9, 10, 17, 18, 19, 31, 32, 33, 47]⟩,
  ⟨(2039,2049),[4, 5, 6, 21, 22, 23, 35, 36, 37, 43]⟩,
  ⟨(2312,2332),[25, 40]⟩,
  ⟨(2342,2353),[12, 15, 30]⟩,
  ⟨(2616,2623),[20, 34, 48, 49, 50]⟩,
  ⟨(2617,2623),[24, 38, 44, 45, 46]⟩,
  ⟨(2888,2920),[39]⟩,
  ⟨(2918,2941),[11, 13, 16, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1409
