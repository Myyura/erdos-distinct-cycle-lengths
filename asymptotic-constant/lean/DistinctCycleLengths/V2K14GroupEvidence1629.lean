module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1629
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(396, 399), (349, 352), (204, 198), (260, 262), (221, 213), (383, 387), (378, 380), (316, 316), (284, 287)]
def word : Nat → Nat := fun i => (masks0_26[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1045,1054),[12]⟩,
  ⟨(1061,1067),[1]⟩,
  ⟨(1143,1152),[3]⟩,
  ⟨(1144,1146),[0]⟩,
  ⟨(1178,1180),[9]⟩,
  ⟨(1413,1415),[2]⟩,
  ⟨(1437,1441),[8]⟩,
  ⟨(1458,1459),[6]⟩,
  ⟨(1506,1515),[5]⟩,
  ⟨(1609,1613),[7]⟩,
  ⟨(1621,1626),[11]⟩,
  ⟨(1800,1804),[10]⟩,
  ⟨(1888,1893),[4]⟩,
  ⟨(1890,1895),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1629
