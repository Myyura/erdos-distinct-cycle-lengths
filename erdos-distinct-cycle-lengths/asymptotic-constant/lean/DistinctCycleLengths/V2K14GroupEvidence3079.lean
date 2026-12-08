module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3079
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(194, 196), (130, 142), (312, 307), (312, 307), (130, 142), (319, 331), (312, 307), (182, 208), (312, 307), (312, 307), (307, 324)]
def word : Nat → Nat := fun i => (masks0_38[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1248),[1]⟩,
  ⟨(1243,1245),[4, 6]⟩,
  ⟨(1250,1312),[10]⟩,
  ⟨(1255,1295),[11]⟩,
  ⟨(1260,1302),[7, 9]⟩,
  ⟨(1262,1300),[0]⟩,
  ⟨(1267,1283),[3]⟩,
  ⟨(1874,1926),[8]⟩,
  ⟨(1879,1909),[13]⟩,
  ⟨(1879,1933),[12, 14]⟩,
  ⟨(1886,1914),[2]⟩,
  ⟨(1891,1897),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3079
