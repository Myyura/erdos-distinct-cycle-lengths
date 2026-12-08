module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R776
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(243, 243), (295, 251), (295, 251), (262, 309), (262, 309), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1430,1435),[1, 3, 15, 29]⟩,
  ⟨(1450,1535),[0, 7]⟩,
  ⟨(1469,1566),[18, 40]⟩,
  ⟨(1575,1580),[6, 13, 44, 50]⟩,
  ⟨(1745,1751),[2, 11, 16, 36]⟩,
  ⟨(1766,1850),[5, 43]⟩,
  ⟨(1784,1882),[19, 31]⟩,
  ⟨(1890,1896),[8, 56]⟩,
  ⟨(2374,2384),[17, 33]⟩,
  ⟨(2375,2383),[4, 9, 22, 23, 30, 41, 46, 53]⟩,
  ⟨(2398,2480),[14, 51]⟩,
  ⟨(2414,2514),[27, 39]⟩,
  ⟨(2520,2528),[48]⟩,
  ⟨(2689,2700),[20, 26, 32, 38]⟩,
  ⟨(2690,2699),[10, 12, 21, 24, 28, 35, 37, 42, 45, 47, 52, 54]⟩,
  ⟨(2714,2795),[49, 55]⟩,
  ⟨(2729,2830),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R776
