module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R101
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(240, 242), (300, 301), (300, 301), (300, 288), (252, 252), (312, 313), (312, 313), (312, 313), (312, 313), (312, 313), (312, 313), (312, 313), (312, 313), (312, 313), (312, 313)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1416,1421),[1, 3]⟩,
  ⟨(1457,1464),[15, 29]⟩,
  ⟨(1479,1488),[18, 40]⟩,
  ⟨(1536,1541),[0, 7]⟩,
  ⟨(1560,1565),[6, 13, 44, 50]⟩,
  ⟨(1728,1734),[2, 11]⟩,
  ⟨(1770,1776),[16, 36]⟩,
  ⟨(1792,1800),[19, 31]⟩,
  ⟨(1848,1854),[5, 43]⟩,
  ⟨(1872,1878),[8, 56]⟩,
  ⟨(2352,2360),[4, 9, 46, 53]⟩,
  ⟨(2394,2400),[17, 33]⟩,
  ⟨(2396,2400),[22, 23, 30, 41]⟩,
  ⟨(2418,2424),[27, 39]⟩,
  ⟨(2472,2480),[14, 51]⟩,
  ⟨(2496,2504),[48]⟩,
  ⟨(2664,2673),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2707,2712),[20, 26, 32, 38]⟩,
  ⟨(2709,2712),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2731,2736),[25, 34]⟩,
  ⟨(2784,2793),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R101
