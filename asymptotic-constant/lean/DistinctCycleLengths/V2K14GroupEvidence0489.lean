module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R489
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 280), (292, 293), (292, 296), (292, 296), (292, 296), (292, 296), (292, 296), (280, 280), (280, 280), (292, 296), (292, 296), (292, 280)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1144,1149),[14]⟩,
  ⟨(1144,1152),[22]⟩,
  ⟨(1152,1156),[0, 13]⟩,
  ⟨(1168,1181),[3]⟩,
  ⟨(1168,1184),[1]⟩,
  ⟨(1728,1741),[6, 8, 16, 25]⟩,
  ⟨(1728,1744),[10, 12, 18, 23]⟩,
  ⟨(1740,1741),[4, 9, 15, 17]⟩,
  ⟨(1740,1744),[2, 11, 19, 21]⟩,
  ⟨(2300,2301),[26]⟩,
  ⟨(2300,2304),[24]⟩,
  ⟨(2312,2333),[27]⟩,
  ⟨(2312,2336),[20]⟩,
  ⟨(2324,2333),[5, 7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R489
