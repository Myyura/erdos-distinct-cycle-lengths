module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R369
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 280), (290, 291), (284, 286), (284, 286), (284, 286), (284, 286), (284, 286), (280, 280), (280, 280), (284, 286), (284, 286), (315, 309)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1132),[22]⟩,
  ⟨(1134,1137),[14]⟩,
  ⟨(1136,1144),[1]⟩,
  ⟨(1142,1149),[3]⟩,
  ⟨(1161,1163),[0, 13]⟩,
  ⟨(1696,1704),[10, 12, 18, 23]⟩,
  ⟨(1702,1709),[6, 8, 16, 25]⟩,
  ⟨(1731,1733),[2, 11, 19, 21]⟩,
  ⟨(1737,1738),[4, 9, 15, 17]⟩,
  ⟨(2264,2276),[20]⟩,
  ⟨(2270,2281),[27]⟩,
  ⟨(2291,2293),[24]⟩,
  ⟨(2297,2298),[26]⟩,
  ⟨(2305,2310),[5, 7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R369
