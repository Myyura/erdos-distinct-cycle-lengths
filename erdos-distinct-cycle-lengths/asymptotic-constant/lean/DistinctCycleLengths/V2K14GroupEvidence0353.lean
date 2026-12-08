module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R353
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 293), (295, 296), (295, 296), (295, 296), (295, 296), (295, 296), (295, 296), (293, 293), (293, 293), (295, 296), (295, 296), (306, 306)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1178),[14, 22]⟩,
  ⟨(1180,1184),[1, 3]⟩,
  ⟨(1189,1191),[0, 13]⟩,
  ⟨(1766,1770),[6, 8, 10, 12, 16, 18, 23, 25]⟩,
  ⟨(1779,1783),[2, 4, 9, 11, 15, 17, 19, 21]⟩,
  ⟨(2356,2362),[20, 27]⟩,
  ⟨(2365,2369),[24, 26]⟩,
  ⟨(2369,2375),[5, 7]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R353
