module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1160
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(210, 220), (356, 359), (356, 359), (368, 383), (356, 383), (392, 383), (222, 220), (222, 208), (356, 335)]
def word : Nat → Nat := fun i => (masks0_15[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1080,1101),[0]⟩,
  ⟨(1101,1104),[7]⟩,
  ⟨(1144,1182),[3]⟩,
  ⟨(1146,1192),[13]⟩,
  ⟨(1156,1170),[1]⟩,
  ⟨(1481,1512),[6]⟩,
  ⟨(1500,1505),[2]⟩,
  ⟨(1512,1517),[4]⟩,
  ⟨(1536,1565),[10]⟩,
  ⟨(1548,1553),[8]⟩,
  ⟨(1560,1577),[12]⟩,
  ⟨(1880,1912),[5]⟩,
  ⟨(1888,1892),[9]⟩,
  ⟨(1900,1904),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1160
