module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R115
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 246), (306, 291), (306, 291), (256, 272), (256, 272), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1444,1447),[1, 3, 15, 29]⟩,
  ⟨(1466,1501),[18, 40]⟩,
  ⟨(1539,1566),[0, 7]⟩,
  ⟨(1590,1595),[6, 13, 44, 50]⟩,
  ⟨(1762,1766),[2, 11, 16, 36]⟩,
  ⟨(1784,1820),[19, 31]⟩,
  ⟨(1858,1884),[5, 43]⟩,
  ⟨(1908,1914),[8, 56]⟩,
  ⟨(2396,2402),[17, 33]⟩,
  ⟨(2398,2404),[4, 9, 22, 23, 30, 41, 46, 53]⟩,
  ⟨(2420,2458),[27, 39]⟩,
  ⟨(2496,2520),[14, 51]⟩,
  ⟨(2544,2552),[48]⟩,
  ⟨(2714,2721),[20, 26, 32, 38]⟩,
  ⟨(2716,2723),[10, 12, 21, 24, 28, 35, 37, 42, 45, 47, 52, 54]⟩,
  ⟨(2738,2777),[25, 34]⟩,
  ⟨(2815,2838),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R115
