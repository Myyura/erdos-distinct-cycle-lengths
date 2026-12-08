module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3081
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(194, 196), (116, 156), (312, 307), (312, 307), (311, 351), (305, 345), (312, 307), (312, 319), (312, 307), (312, 307)]
def word : Nat → Nat := fun i => (masks0_34[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1248),[9]⟩,
  ⟨(1239,1311),[0]⟩,
  ⟨(1239,1323),[3]⟩,
  ⟨(1240,1248),[4, 14]⟩,
  ⟨(1240,1310),[2]⟩,
  ⟨(1240,1322),[11]⟩,
  ⟨(1245,1317),[1, 7]⟩,
  ⟨(1863,1925),[10]⟩,
  ⟨(1863,1937),[13]⟩,
  ⟨(1864,1924),[8]⟩,
  ⟨(1864,1936),[5]⟩,
  ⟨(1869,1943),[6, 12]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 15 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 15 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3081
