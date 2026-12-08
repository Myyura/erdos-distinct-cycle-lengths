module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R689
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 242), (279, 260), (279, 260), (314, 322), (283, 294), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313), (318, 313)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1443),[1, 3]⟩,
  ⟨(1450,1474),[15, 29]⟩,
  ⟨(1459,1512),[0, 7]⟩,
  ⟨(1551,1555),[18, 40]⟩,
  ⟨(1565,1590),[6, 13, 44, 50]⟩,
  ⟨(1735,1761),[2, 11]⟩,
  ⟨(1763,1792),[16, 36]⟩,
  ⟨(1772,1830),[5, 43]⟩,
  ⟨(1868,1869),[19, 31]⟩,
  ⟨(1878,1908),[8, 56]⟩,
  ⟨(2361,2397),[4, 9, 46, 53]⟩,
  ⟨(2388,2427),[17, 33]⟩,
  ⟨(2389,2428),[22, 23, 30, 41]⟩,
  ⟨(2398,2466),[14, 51]⟩,
  ⟨(2494,2505),[27, 39]⟩,
  ⟨(2504,2544),[48]⟩,
  ⟨(2674,2715),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2701,2745),[20, 26, 32, 38]⟩,
  ⟨(2702,2746),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2711,2784),[49, 55]⟩,
  ⟨(2807,2823),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R689
