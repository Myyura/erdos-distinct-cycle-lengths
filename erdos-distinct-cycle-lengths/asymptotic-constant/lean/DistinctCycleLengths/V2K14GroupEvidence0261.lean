module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R261
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 247), (246, 247), (246, 247), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319), (302, 303), (318, 319), (318, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1430,1435),[3]⟩,
  ⟨(1446,1451),[0, 1, 7, 15, 29]⟩,
  ⟨(1574,1579),[6, 13, 40]⟩,
  ⟨(1590,1595),[18, 44, 50]⟩,
  ⟨(1748,1754),[5, 11]⟩,
  ⟨(1764,1770),[2, 16, 36, 43]⟩,
  ⟨(1892,1898),[19, 56]⟩,
  ⟨(1908,1914),[8, 31]⟩,
  ⟨(2384,2392),[4, 14, 22, 33, 41, 53]⟩,
  ⟨(2400,2408),[9, 17, 23, 30, 46, 51]⟩,
  ⟨(2528,2536),[27, 48]⟩,
  ⟨(2544,2552),[39]⟩,
  ⟨(2702,2711),[12, 20, 21, 26, 28, 35, 42, 47, 49, 54, 55]⟩,
  ⟨(2718,2727),[10, 24, 32, 37, 38, 45, 52]⟩,
  ⟨(2846,2855),[34]⟩,
  ⟨(2862,2871),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R261
