module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R50
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 276), (286, 287), (280, 284), (280, 284), (280, 284), (280, 284), (280, 284), (276, 276), (276, 276), (280, 284), (280, 284), (312, 300)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1120),[22]⟩,
  ⟨(1118,1123),[14]⟩,
  ⟨(1120,1136),[1]⟩,
  ⟨(1126,1139),[3]⟩,
  ⟨(1144,1148),[0, 13]⟩,
  ⟨(1672,1688),[10, 12, 18, 23]⟩,
  ⟨(1678,1691),[6, 8, 16, 25]⟩,
  ⟨(1708,1712),[2, 11, 19, 21]⟩,
  ⟨(1714,1715),[4, 9, 15, 17]⟩,
  ⟨(2232,2256),[20]⟩,
  ⟨(2238,2259),[27]⟩,
  ⟨(2260,2264),[24]⟩,
  ⟨(2266,2267),[26]⟩,
  ⟨(2274,2283),[5, 7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R50
