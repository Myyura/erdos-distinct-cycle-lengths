module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R895
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 284), (294, 294), (287, 288), (287, 288), (287, 288), (287, 288), (287, 288), (284, 284), (284, 284), (287, 288), (287, 288), (324, 323)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1142,1144),[22]⟩,
  ⟨(1148,1152),[1]⟩,
  ⟨(1149,1150),[14]⟩,
  ⟨(1155,1158),[3]⟩,
  ⟨(1182,1183),[0, 13]⟩,
  ⟨(1716,1720),[10, 12, 18, 23]⟩,
  ⟨(1723,1726),[6, 8, 16, 25]⟩,
  ⟨(1756,1759),[2, 11, 19, 21]⟩,
  ⟨(1763,1765),[4, 9, 15, 17]⟩,
  ⟨(2290,2296),[20]⟩,
  ⟨(2297,2302),[27]⟩,
  ⟨(2324,2327),[24]⟩,
  ⟨(2331,2333),[26]⟩,
  ⟨(2337,2341),[5, 7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R895
