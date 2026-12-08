module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R844
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 246), (305, 306), (305, 306), (242, 231), (253, 255), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1415,1422),[15, 29]⟩,
  ⟨(1433,1439),[1, 3]⟩,
  ⟨(1434,1440),[18, 40]⟩,
  ⟨(1555,1560),[0, 7]⟩,
  ⟨(1575,1580),[6, 13, 44, 50]⟩,
  ⟨(1731,1737),[16, 36]⟩,
  ⟨(1748,1755),[2, 11]⟩,
  ⟨(1750,1755),[19, 31]⟩,
  ⟨(1870,1876),[5, 43]⟩,
  ⟨(1890,1896),[8, 56]⟩,
  ⟨(2362,2365),[17, 33]⟩,
  ⟨(2363,2367),[22, 23, 30, 41]⟩,
  ⟨(2378,2387),[4, 9, 46, 53]⟩,
  ⟨(2382,2385),[27, 39]⟩,
  ⟨(2500,2508),[14, 51]⟩,
  ⟨(2520,2528),[48]⟩,
  ⟨(2678,2680),[20, 26, 32, 38]⟩,
  ⟨(2679,2682),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2693,2703),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2698,2700),[25, 34]⟩,
  ⟨(2815,2824),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R844
