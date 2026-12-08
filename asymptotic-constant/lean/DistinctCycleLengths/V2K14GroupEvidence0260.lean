module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R260
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 247), (246, 247), (246, 247), (332, 323), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1449,1454),[0, 1, 3, 7]⟩,
  ⟨(1457,1462),[15, 29]⟩,
  ⟨(1595,1600),[6, 13, 44, 50]⟩,
  ⟨(1603,1608),[18, 40]⟩,
  ⟨(1768,1774),[2, 5, 11, 43]⟩,
  ⟨(1777,1781),[16, 36]⟩,
  ⟨(1914,1920),[8, 56]⟩,
  ⟨(1923,1927),[19, 31]⟩,
  ⟨(2406,2414),[4, 9, 14, 46, 51, 53]⟩,
  ⟨(2417,2419),[17, 22, 23, 30, 33, 41]⟩,
  ⟨(2552,2560),[48]⟩,
  ⟨(2563,2565),[27, 39]⟩,
  ⟨(2725,2734),[10, 12, 45, 47, 49, 52, 54, 55]⟩,
  ⟨(2737,2738),[20, 21, 24, 26, 28, 32, 35, 37, 38, 42]⟩,
  ⟨(2883,2884),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R260
