module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R674
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 239), (265, 269), (265, 269), (356, 341), (292, 281), (315, 311), (315, 311), (315, 311), (315, 311), (315, 311), (315, 311), (315, 311), (315, 311), (315, 311), (315, 311)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1411,1429),[1, 3]⟩,
  ⟨(1471,1475),[0, 7]⟩,
  ⟨(1471,1493),[15, 29]⟩,
  ⟨(1555,1575),[6, 13, 44, 50]⟩,
  ⟨(1555,1593),[18, 40]⟩,
  ⟨(1722,1744),[2, 11]⟩,
  ⟨(1782,1790),[5, 43]⟩,
  ⟨(1782,1808),[16, 36]⟩,
  ⟨(1866,1890),[8, 56]⟩,
  ⟨(1866,1908),[19, 31]⟩,
  ⟨(2344,2374),[4, 9, 46, 53]⟩,
  ⟨(2404,2420),[14, 51]⟩,
  ⟨(2404,2438),[17, 22, 23, 30, 33, 41]⟩,
  ⟨(2488,2520),[48]⟩,
  ⟨(2488,2538),[27, 39]⟩,
  ⟨(2655,2689),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2715,2735),[49, 55]⟩,
  ⟨(2715,2753),[20, 21, 24, 26, 28, 32, 35, 37, 38, 42]⟩,
  ⟨(2799,2853),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R674
