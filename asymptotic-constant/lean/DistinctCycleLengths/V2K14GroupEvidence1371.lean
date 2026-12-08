module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1371
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 294), (302, 304), (302, 304), (302, 304), (302, 304), (302, 304), (302, 304), (297, 294), (297, 294), (302, 304), (302, 304), (297, 294)]
def word : Nat → Nat := fun i => (masks0_80[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1198),[6, 13, 14, 15]⟩,
  ⟨(1208,1216),[1, 3]⟩,
  ⟨(1802,1804),[0, 2, 4, 5, 8, 9, 10, 11, 16, 17, 18, 19, 22, 23, 25, 27]⟩,
  ⟨(2392,2396),[24, 26]⟩,
  ⟨(2406,2412),[7, 12, 20, 21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1371
