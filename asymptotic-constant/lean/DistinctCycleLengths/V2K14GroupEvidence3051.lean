module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3051
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 279), (278, 279), (314, 354), (278, 279), (361, 362), (147, 187), (139, 139), (347, 348), (269, 268), (328, 368)]
def word : Nat → Nat := fun i => (masks0_31[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(920,1001),[0]⟩,
  ⟨(977,978),[5]⟩,
  ⟨(1103,1105),[1]⟩,
  ⟨(1239,1321),[6, 11]⟩,
  ⟨(1467,1548),[2]⟩,
  ⟨(1494,1575),[12]⟩,
  ⟨(1503,1586),[10]⟩,
  ⟨(1522,1603),[9]⟩,
  ⟨(1531,1614),[7]⟩,
  ⟨(1542,1547),[3]⟩,
  ⟨(1786,1868),[8, 13]⟩,
  ⟨(1906,1990),[4]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3051
