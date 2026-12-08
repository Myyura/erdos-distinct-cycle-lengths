module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1005
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 137), (152, 154), (152, 154), (164, 166), (164, 166), (164, 166), (164, 166), (142, 137), (176, 178), (142, 137), (164, 166), (142, 137)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1200),[0, 15]⟩,
  ⟨(1212,1224),[6]⟩,
  ⟨(1236,1248),[26]⟩,
  ⟨(1548,1554),[2, 3]⟩,
  ⟨(1572,1578),[1, 22]⟩,
  ⟨(1596,1602),[7, 17]⟩,
  ⟨(1620,1626),[8, 13]⟩,
  ⟨(1828,1832),[16]⟩,
  ⟨(1852,1856),[5]⟩,
  ⟨(1876,1880),[11]⟩,
  ⟨(1900,1904),[25]⟩,
  ⟨(2126,2140),[4, 18, 19, 28]⟩,
  ⟨(2150,2164),[14, 20, 23, 27]⟩,
  ⟨(2488,2492),[21]⟩,
  ⟨(2512,2516),[12]⟩,
  ⟨(2536,2540),[10, 24]⟩,
  ⟨(2600,2632),[9]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1005
