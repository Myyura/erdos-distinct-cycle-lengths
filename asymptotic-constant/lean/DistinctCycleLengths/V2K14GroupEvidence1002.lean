module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1002
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(109, 114), (182, 172), (182, 184), (182, 184), (182, 184), (97, 108), (188, 190), (188, 178), (97, 96)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1092,1104),[1, 3]⟩,
  ⟨(1140,1144),[13]⟩,
  ⟨(1140,1156),[0, 6]⟩,
  ⟨(1476,1492),[9]⟩,
  ⟨(1492,1524),[11]⟩,
  ⟨(1512,1516),[2, 4, 8]⟩,
  ⟨(1516,1560),[10]⟩,
  ⟨(1844,1856),[7]⟩,
  ⟨(1868,1892),[5]⟩,
  ⟨(1892,1916),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1002
