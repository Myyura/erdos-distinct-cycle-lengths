module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3044
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (345, 370), (345, 370), (131, 143), (312, 312), (302, 302), (240, 229), (276, 282), (330, 342), (340, 352)]
def word : Nat → Nat := fun i => (masks0_30[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(930,969),[7]⟩,
  ⟨(946,976),[6]⟩,
  ⟨(1125,1130),[11]⟩,
  ⟨(1256,1305),[0, 1]⟩,
  ⟨(1496,1534),[8, 9]⟩,
  ⟨(1522,1577),[5]⟩,
  ⟨(1524,1537),[10]⟩,
  ⟨(1542,1597),[4]⟩,
  ⟨(1580,1636),[3]⟩,
  ⟨(1762,1806),[13]⟩,
  ⟨(1782,1826),[12]⟩,
  ⟨(1974,2048),[2]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3044
