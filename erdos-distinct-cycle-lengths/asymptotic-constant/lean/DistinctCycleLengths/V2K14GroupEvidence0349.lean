module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R349
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(330, 320), (291, 295), (291, 295), (291, 295), (291, 295), (291, 295), (291, 295), (330, 320), (330, 320), (291, 295), (291, 298), (330, 323)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1164,1180),[3]⟩,
  ⟨(1164,1183),[1]⟩,
  ⟨(1230,1242),[14, 22]⟩,
  ⟨(1233,1242),[0]⟩,
  ⟨(1236,1242),[13]⟩,
  ⟨(1820,1824),[6, 10, 18, 25]⟩,
  ⟨(1823,1824),[4, 8, 11, 12, 15, 16, 19, 23]⟩,
  ⟨(1824,1826),[2, 9, 17, 21]⟩,
  ⟨(2406,2413),[7, 20, 27]⟩,
  ⟨(2406,2416),[5]⟩,
  ⟨(2463,2484),[26]⟩,
  ⟨(2466,2484),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R349
