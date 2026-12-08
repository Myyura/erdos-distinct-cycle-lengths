module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R702
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 314), (303, 301), (313, 314), (303, 301), (313, 314), (313, 314), (303, 301), (313, 314), (303, 301), (313, 314), (313, 314), (313, 314)]
def word : Nat → Nat := fun i => (masks0_60[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1230,1232),[12, 14]⟩,
  ⟨(1242,1243),[1, 4]⟩,
  ⟨(1544,1545),[0, 6, 15, 22]⟩,
  ⟨(1555,1557),[3, 8, 17, 27]⟩,
  ⟨(1845,1848),[9, 10]⟩,
  ⟨(1868,1871),[16, 19]⟩,
  ⟨(2159,2161),[2, 11, 18, 24]⟩,
  ⟨(2171,2172),[5, 13, 20, 28]⟩,
  ⟨(2460,2464),[7]⟩,
  ⟨(2473,2474),[25, 26]⟩,
  ⟨(2484,2486),[23]⟩,
  ⟨(2504,2512),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R702
