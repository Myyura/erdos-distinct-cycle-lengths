module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1467
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(402, 409), (353, 347), (201, 207), (267, 265), (230, 222), (374, 387), (370, 374), (314, 302), (286, 285)]
def word : Nat → Nat := fun i => (masks0_26[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1030,1046),[12]⟩,
  ⟨(1058,1069),[1]⟩,
  ⟨(1150,1154),[3]⟩,
  ⟨(1156,1166),[0]⟩,
  ⟨(1176,1185),[9]⟩,
  ⟨(1406,1421),[2]⟩,
  ⟨(1444,1448),[8]⟩,
  ⟨(1448,1467),[6]⟩,
  ⟨(1514,1517),[5]⟩,
  ⟨(1614,1642),[11]⟩,
  ⟨(1626,1630),[7]⟩,
  ⟨(1807,1812),[10]⟩,
  ⟨(1879,1882),[13]⟩,
  ⟨(1902,1908),[4]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1467
