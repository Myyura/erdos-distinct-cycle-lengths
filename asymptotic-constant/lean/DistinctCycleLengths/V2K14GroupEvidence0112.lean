module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R112
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 247), (306, 307), (306, 307), (243, 232), (255, 256), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1429),[15, 29]⟩,
  ⟨(1441,1446),[1, 3]⟩,
  ⟨(1442,1449),[18, 40]⟩,
  ⟨(1563,1568),[0, 7]⟩,
  ⟨(1585,1590),[6, 13, 44, 50]⟩,
  ⟨(1740,1746),[16, 36]⟩,
  ⟨(1758,1764),[2, 11]⟩,
  ⟨(1760,1766),[19, 31]⟩,
  ⟨(1880,1886),[5, 43]⟩,
  ⟨(1902,1908),[8, 56]⟩,
  ⟨(2374,2378),[17, 33]⟩,
  ⟨(2376,2380),[22, 23, 30, 41]⟩,
  ⟨(2392,2400),[4, 9, 46, 53]⟩,
  ⟨(2396,2400),[27, 39]⟩,
  ⟨(2514,2522),[14, 51]⟩,
  ⟨(2536,2544),[48]⟩,
  ⟨(2692,2695),[20, 26, 32, 38]⟩,
  ⟨(2694,2697),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2709,2718),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2714,2717),[25, 34]⟩,
  ⟨(2831,2840),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R112
