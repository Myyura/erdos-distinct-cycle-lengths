module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R117
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(327, 327), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1515,1520),[0, 6, 7, 13, 18, 40, 44, 50]⟩,
  ⟨(1539,1543),[1, 3, 15, 29]⟩,
  ⟨(1818,1824),[5, 8, 19, 31, 43, 56]⟩,
  ⟨(1842,1847),[2, 11, 16, 36]⟩,
  ⟨(2424,2432),[14, 17, 27, 33, 39, 48, 51]⟩,
  ⟨(2448,2455),[4, 9, 22, 23, 30, 41, 46, 53]⟩,
  ⟨(2727,2736),[20, 25, 26, 32, 34, 38, 49, 55]⟩,
  ⟨(2751,2759),[10, 12, 21, 24, 28, 35, 37, 42, 45, 47, 52, 54]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R117
