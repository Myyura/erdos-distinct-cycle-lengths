module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R613
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(241, 245), (248, 267), (248, 267), (340, 327), (305, 295), (313, 318), (313, 318), (313, 318), (313, 318), (313, 318), (313, 318), (313, 318), (313, 318), (313, 318), (313, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1420,1443),[1, 3]⟩,
  ⟨(1435,1488),[0, 7]⟩,
  ⟨(1455,1475),[15, 29]⟩,
  ⟨(1565,1590),[6, 13, 44, 50]⟩,
  ⟨(1576,1584),[18, 40]⟩,
  ⟨(1733,1761),[2, 11]⟩,
  ⟨(1748,1806),[5, 43]⟩,
  ⟨(1768,1793),[16, 36]⟩,
  ⟨(1878,1908),[8, 56]⟩,
  ⟨(1894,1897),[19, 31]⟩,
  ⟨(2359,2397),[4, 9, 46, 53]⟩,
  ⟨(2374,2442),[14, 51]⟩,
  ⟨(2393,2428),[17, 33]⟩,
  ⟨(2394,2429),[22, 23, 30, 41]⟩,
  ⟨(2504,2544),[48]⟩,
  ⟨(2523,2530),[27, 39]⟩,
  ⟨(2672,2715),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2687,2760),[49, 55]⟩,
  ⟨(2706,2746),[20, 26, 32, 38]⟩,
  ⟨(2707,2747),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2836,2848),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R613
