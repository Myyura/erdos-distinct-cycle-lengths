module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R688
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 245), (305, 245), (305, 245), (292, 343), (255, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1439,1444),[1, 3]⟩,
  ⟨(1444,1561),[0, 7]⟩,
  ⟨(1469,1476),[15, 29]⟩,
  ⟨(1498,1615),[18, 40]⟩,
  ⟨(1585,1590),[6, 13, 44, 50]⟩,
  ⟨(1756,1762),[2, 11]⟩,
  ⟨(1762,1878),[5, 43]⟩,
  ⟨(1787,1793),[16, 36]⟩,
  ⟨(1815,1933),[19, 31]⟩,
  ⟨(1902,1908),[8, 56]⟩,
  ⟨(2390,2398),[4, 9, 46, 53]⟩,
  ⟨(2398,2512),[14, 51]⟩,
  ⟨(2423,2425),[17, 33]⟩,
  ⟨(2423,2427),[22, 23, 30, 41]⟩,
  ⟨(2449,2569),[27, 39]⟩,
  ⟨(2536,2544),[48]⟩,
  ⟨(2707,2716),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2716,2829),[49, 55]⟩,
  ⟨(2741,2742),[20, 26, 32, 38]⟩,
  ⟨(2741,2744),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2766,2887),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R688
