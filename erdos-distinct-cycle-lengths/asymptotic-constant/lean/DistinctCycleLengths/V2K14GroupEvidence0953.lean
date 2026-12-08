module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R953
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 309), (304, 296), (306, 309), (304, 296), (306, 309), (306, 309), (304, 296), (306, 309), (306, 309), (304, 296), (306, 309), (306, 309)]
def word : Nat → Nat := fun i => (masks0_57[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1210,1220),[6, 15]⟩,
  ⟨(1224,1236),[0, 24]⟩,
  ⟨(1519,1526),[1, 3, 4, 7, 8, 13, 19, 22]⟩,
  ⟨(1828,1832),[5, 9, 16, 26]⟩,
  ⟨(2137,2138),[2, 14, 17, 18, 20, 23, 27, 28]⟩,
  ⟨(2420,2440),[11, 12, 21]⟩,
  ⟨(2444,2446),[10, 25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R953
