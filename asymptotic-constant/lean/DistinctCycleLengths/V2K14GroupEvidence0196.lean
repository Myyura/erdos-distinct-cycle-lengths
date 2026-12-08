module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R196
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 142), (340, 341), (340, 341), (340, 341), (340, 341), (269, 270), (269, 270), (269, 270), (269, 270), (284, 284), (284, 284), (269, 270), (269, 270), (284, 284), (284, 284)]
def word : Nat → Nat := fun i => (masks0_137[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(964,966),[0, 26]⟩,
  ⟨(1106,1108),[2, 25, 38]⟩,
  ⟨(1502,1506),[1, 14]⟩,
  ⟨(1629,1634),[3, 7]⟩,
  ⟨(1644,1648),[24, 37]⟩,
  ⟨(1913,1918),[4, 5, 8, 9, 15, 19, 27, 31]⟩,
  ⟨(2040,2046),[13, 23]⟩,
  ⟨(2182,2188),[36]⟩,
  ⟨(2197,2202),[6, 10, 16, 17, 20, 21, 28, 29, 32, 33, 39, 43]⟩,
  ⟨(2481,2486),[18, 22, 30, 34, 40, 41, 44, 45]⟩,
  ⟨(2578,2586),[12, 35]⟩,
  ⟨(2765,2770),[42, 46]⟩,
  ⟨(2974,2984),[11]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R196
