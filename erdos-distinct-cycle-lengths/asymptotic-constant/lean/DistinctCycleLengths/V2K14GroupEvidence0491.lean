module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R491
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 280), (293, 294), (297, 299), (297, 299), (297, 299), (297, 299), (297, 299), (280, 280), (280, 280), (297, 299), (297, 299), (277, 271)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1149,1151),[0, 13]⟩,
  ⟨(1150,1153),[14]⟩,
  ⟨(1154,1158),[22]⟩,
  ⟨(1184,1191),[3]⟩,
  ⟨(1188,1196),[1]⟩,
  ⟨(1741,1742),[4, 9, 15, 17]⟩,
  ⟨(1744,1751),[6, 8, 16, 25]⟩,
  ⟨(1745,1747),[2, 11, 19, 21]⟩,
  ⟨(1748,1756),[10, 12, 18, 23]⟩,
  ⟨(2301,2302),[26]⟩,
  ⟨(2305,2307),[24]⟩,
  ⟨(2335,2340),[5, 7]⟩,
  ⟨(2338,2349),[27]⟩,
  ⟨(2342,2354),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R491
