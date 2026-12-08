module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3080
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 307), (314, 312), (314, 307), (314, 307), (182, 208), (307, 347), (194, 196), (314, 307), (314, 307), (115, 155), (115, 155)]
def word : Nat → Nat := fun i => (masks0_36[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1256),[3]⟩,
  ⟨(1232,1324),[9]⟩,
  ⟨(1232,1329),[1]⟩,
  ⟨(1233,1256),[7, 11]⟩,
  ⟨(1234,1328),[2, 6]⟩,
  ⟨(1244,1312),[12]⟩,
  ⟨(1244,1317),[0]⟩,
  ⟨(1860,1938),[13]⟩,
  ⟨(1860,1943),[5]⟩,
  ⟨(1862,1947),[10, 14]⟩,
  ⟨(1872,1926),[8]⟩,
  ⟨(1872,1931),[4]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3080
