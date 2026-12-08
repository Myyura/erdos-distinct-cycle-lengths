module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R988
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 306), (304, 320), (316, 320), (302, 310), (314, 310), (304, 306), (314, 310), (314, 310), (314, 313)]
def word : Nat → Nat := fun i => (masks0_18[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1226,1242),[7]⟩,
  ⟨(1234,1236),[11]⟩,
  ⟨(1238,1256),[9]⟩,
  ⟨(1239,1246),[14]⟩,
  ⟨(1243,1244),[2]⟩,
  ⟨(1246,1248),[1, 3]⟩,
  ⟨(1248,1263),[4]⟩,
  ⟨(1249,1260),[0]⟩,
  ⟨(1854,1879),[8]⟩,
  ⟨(1862,1878),[13]⟩,
  ⟨(1864,1869),[6]⟩,
  ⟨(1864,1880),[5]⟩,
  ⟨(1865,1866),[10, 12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R988
