module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1065
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(225, 270), (310, 306), (310, 306), (258, 254), (258, 254), (320, 316), (320, 316), (320, 316), (320, 316), (320, 316), (320, 316), (320, 316), (320, 316), (320, 316), (320, 316)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1433,1462),[1, 3, 15, 29]⟩,
  ⟨(1456,1476),[18, 40]⟩,
  ⟨(1560,1580),[0, 7]⟩,
  ⟨(1580,1600),[6, 13, 44, 50]⟩,
  ⟨(1753,1778),[2, 11, 16, 36]⟩,
  ⟨(1772,1796),[19, 31]⟩,
  ⟨(1876,1900),[5, 43]⟩,
  ⟨(1896,1920),[8, 56]⟩,
  ⟨(2384,2416),[17, 33]⟩,
  ⟨(2393,2410),[4, 9, 22, 23, 30, 41, 46, 53]⟩,
  ⟨(2404,2436),[27, 39]⟩,
  ⟨(2508,2540),[14, 51]⟩,
  ⟨(2528,2560),[48]⟩,
  ⟨(2700,2736),[20, 26, 32, 38]⟩,
  ⟨(2713,2726),[10, 12, 21, 24, 28, 35, 37, 42, 45, 47, 52, 54]⟩,
  ⟨(2720,2756),[25, 34]⟩,
  ⟨(2824,2860),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1065
