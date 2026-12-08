module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1233
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(207, 184), (361, 368), (361, 368), (361, 392), (361, 368), (207, 208), (361, 368), (361, 344), (207, 208)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1083,1104),[1, 3]⟩,
  ⟨(1128,1136),[0, 13]⟩,
  ⟨(1136,1152),[6]⟩,
  ⟨(1472,1497),[8]⟩,
  ⟨(1496,1497),[2, 4, 9]⟩,
  ⟨(1497,1520),[10]⟩,
  ⟨(1497,1544),[11]⟩,
  ⟨(1840,1858),[12]⟩,
  ⟨(1858,1864),[5]⟩,
  ⟨(1858,1912),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1233
