module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R368
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 284), (293, 294), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 284), (284, 284), (284, 285), (284, 285), (334, 331)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1138),[22]⟩,
  ⟨(1136,1140),[1]⟩,
  ⟨(1145,1147),[14]⟩,
  ⟨(1145,1149),[3]⟩,
  ⟨(1185,1186),[0, 13]⟩,
  ⟨(1704,1708),[10, 12, 18, 23]⟩,
  ⟨(1713,1717),[6, 8, 16, 25]⟩,
  ⟨(1754,1755),[2, 11, 19, 21]⟩,
  ⟨(1763,1764),[4, 9, 15, 17]⟩,
  ⟨(2272,2278),[20]⟩,
  ⟨(2281,2287),[27]⟩,
  ⟨(2322,2323),[24]⟩,
  ⟨(2331,2332),[26]⟩,
  ⟨(2331,2334),[5, 7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R368
