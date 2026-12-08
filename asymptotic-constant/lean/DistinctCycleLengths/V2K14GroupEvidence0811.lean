module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R811
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(358, 357), (254, 255), (254, 255), (326, 327), (326, 327), (326, 327), (326, 327), (286, 286), (326, 327), (286, 286), (326, 327), (286, 286)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1224,1225),[0, 15]⟩,
  ⟨(1224,1226),[6, 26]⟩,
  ⟨(1446,1450),[2, 3, 22]⟩,
  ⟨(1590,1593),[1, 7]⟩,
  ⟨(1590,1594),[8, 13, 17]⟩,
  ⟨(1732,1736),[16]⟩,
  ⟨(1876,1879),[5, 11]⟩,
  ⟨(1876,1880),[25]⟩,
  ⟨(2018,2022),[28]⟩,
  ⟨(2162,2165),[4, 14, 18, 19, 23, 27]⟩,
  ⟨(2162,2166),[20]⟩,
  ⟨(2384,2390),[12, 21]⟩,
  ⟨(2464,2472),[9]⟩,
  ⟨(2528,2533),[10, 24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R811
