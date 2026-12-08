module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1227
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(229, 220), (365, 363), (360, 356), (336, 392), (386, 342), (200, 196), (384, 344), (372, 370), (224, 220)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1063,1109),[3]⟩,
  ⟨(1094,1104),[1]⟩,
  ⟨(1130,1171),[6]⟩,
  ⟨(1130,1180),[13]⟩,
  ⟨(1138,1199),[0]⟩,
  ⟨(1489,1588),[4]⟩,
  ⟨(1491,1552),[8]⟩,
  ⟨(1494,1530),[11]⟩,
  ⟨(1505,1521),[9]⟩,
  ⟨(1508,1509),[10]⟩,
  ⟨(1521,1558),[2]⟩,
  ⟨(1828,1931),[12]⟩,
  ⟨(1869,1871),[7]⟩,
  ⟨(1909,1910),[5]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 14 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 14 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1227
