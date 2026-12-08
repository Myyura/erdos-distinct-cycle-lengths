module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1441
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 311), (315, 312), (313, 314), (315, 313), (312, 311), (315, 311), (311, 310), (310, 309), (314, 310)]
def word : Nat → Nat := fun i => (masks0_18[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1240,1250),[14]⟩,
  ⟨(1243,1251),[2]⟩,
  ⟨(1244,1251),[3]⟩,
  ⟨(1245,1253),[11]⟩,
  ⟨(1246,1252),[0]⟩,
  ⟨(1246,1253),[4, 9]⟩,
  ⟨(1247,1251),[1]⟩,
  ⟨(1247,1258),[7]⟩,
  ⟨(1864,1879),[10]⟩,
  ⟨(1865,1878),[6]⟩,
  ⟨(1866,1874),[13]⟩,
  ⟨(1869,1876),[5]⟩,
  ⟨(1869,1881),[12]⟩,
  ⟨(1871,1884),[8]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1441
