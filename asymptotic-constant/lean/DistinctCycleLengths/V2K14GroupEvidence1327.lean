module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1327
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 307), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (315, 307), (315, 307), (277, 280), (277, 282), (315, 310)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1120),[3]⟩,
  ⟨(1108,1122),[1]⟩,
  ⟨(1174,1184),[14, 22]⟩,
  ⟨(1177,1184),[0]⟩,
  ⟨(1179,1184),[13]⟩,
  ⟨(1734,1738),[6, 10, 18, 25]⟩,
  ⟨(1736,1738),[8, 12, 16, 23]⟩,
  ⟨(1737,1738),[4, 11, 15, 19]⟩,
  ⟨(1738,1739),[2, 9, 17, 21]⟩,
  ⟨(2292,2296),[20, 27]⟩,
  ⟨(2292,2297),[7]⟩,
  ⟨(2292,2299),[5]⟩,
  ⟨(2351,2368),[26]⟩,
  ⟨(2353,2368),[24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1327
