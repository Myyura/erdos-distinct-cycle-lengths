module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R257
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 247), (306, 307), (306, 307), (281, 275), (256, 257), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1444,1449),[1, 3]⟩,
  ⟨(1467,1469),[15, 29]⟩,
  ⟨(1489,1491),[18, 40]⟩,
  ⟨(1566,1571),[0, 7]⟩,
  ⟨(1590,1595),[6, 13, 44, 50]⟩,
  ⟨(1762,1768),[2, 11]⟩,
  ⟨(1786,1787),[16, 36]⟩,
  ⟨(1808,1809),[19, 31]⟩,
  ⟨(1884,1890),[5, 43]⟩,
  ⟨(1908,1914),[8, 56]⟩,
  ⟨(2398,2406),[4, 9, 46, 53]⟩,
  ⟨(2421,2422),[17, 33]⟩,
  ⟨(2423,2424),[22, 23, 30, 41]⟩,
  ⟨(2445,2446),[27, 39]⟩,
  ⟨(2520,2528),[14, 51]⟩,
  ⟨(2544,2552),[48]⟩,
  ⟨(2716,2725),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2739,2741),[20, 26, 32, 38]⟩,
  ⟨(2741,2743),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2763,2765),[25, 34]⟩,
  ⟨(2838,2847),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R257
