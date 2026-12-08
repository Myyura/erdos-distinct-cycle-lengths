module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R594
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 286), (245, 242), (275, 286), (318, 313), (318, 313), (287, 268), (287, 268), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1443),[0, 1, 7, 29]⟩,
  ⟨(1475,1528),[13, 44]⟩,
  ⟨(1504,1511),[3, 15]⟩,
  ⟨(1565,1590),[6, 18, 40, 50]⟩,
  ⟨(1735,1761),[5, 11, 16, 43]⟩,
  ⟨(1788,1846),[8, 31]⟩,
  ⟨(1822,1824),[2, 36]⟩,
  ⟨(1878,1908),[19, 56]⟩,
  ⟨(2360,2396),[9, 30]⟩,
  ⟨(2361,2397),[4, 14, 17, 23, 33, 41, 46, 51]⟩,
  ⟨(2414,2482),[27, 48]⟩,
  ⟨(2450,2458),[22, 53]⟩,
  ⟨(2504,2544),[39]⟩,
  ⟨(2673,2714),[12, 24, 35, 45]⟩,
  ⟨(2674,2715),[10, 20, 21, 26, 28, 32, 37, 38, 47, 49, 54, 55]⟩,
  ⟨(2727,2800),[25, 34]⟩,
  ⟨(2763,2776),[42, 52]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R594
