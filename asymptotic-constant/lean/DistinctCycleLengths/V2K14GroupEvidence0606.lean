module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R606
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(240, 245), (300, 305), (300, 305), (300, 292), (252, 255), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1416,1439),[1, 3]⟩,
  ⟨(1464,1476),[15, 29]⟩,
  ⟨(1488,1498),[18, 40]⟩,
  ⟨(1536,1561),[0, 7]⟩,
  ⟨(1560,1585),[6, 13, 44, 50]⟩,
  ⟨(1728,1756),[2, 11]⟩,
  ⟨(1776,1793),[16, 36]⟩,
  ⟨(1800,1815),[19, 31]⟩,
  ⟨(1848,1878),[5, 43]⟩,
  ⟨(1872,1902),[8, 56]⟩,
  ⟨(2352,2390),[4, 9, 46, 53]⟩,
  ⟨(2400,2425),[17, 33]⟩,
  ⟨(2400,2427),[22, 23, 30, 41]⟩,
  ⟨(2424,2449),[27, 39]⟩,
  ⟨(2472,2512),[14, 51]⟩,
  ⟨(2496,2536),[48]⟩,
  ⟨(2664,2707),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2712,2742),[20, 26, 32, 38]⟩,
  ⟨(2712,2744),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2736,2766),[25, 34]⟩,
  ⟨(2784,2829),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R606
