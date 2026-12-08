module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1234
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(219, 219), (361, 363), (373, 399), (361, 363), (361, 358), (221, 221), (361, 334), (373, 375), (226, 198)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1095,1096),[1, 3]⟩,
  ⟨(1128,1181),[13]⟩,
  ⟨(1162,1166),[6]⟩,
  ⟨(1174,1179),[0]⟩,
  ⟨(1472,1528),[4]⟩,
  ⟨(1474,1530),[11]⟩,
  ⟨(1535,1536),[8, 10]⟩,
  ⟨(1552,1554),[2]⟩,
  ⟨(1554,1556),[9]⟩,
  ⟨(1852,1901),[5]⟩,
  ⟨(1902,1903),[7]⟩,
  ⟨(1906,1908),[12]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 14 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 14 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1234
