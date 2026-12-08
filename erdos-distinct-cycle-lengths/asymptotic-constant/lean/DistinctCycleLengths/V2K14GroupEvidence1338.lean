module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1338
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(230, 228), (296, 297), (296, 297), (296, 297), (296, 297), (296, 297), (296, 297), (304, 305), (296, 297), (296, 297), (296, 297), (296, 297)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1119),[6]⟩,
  ⟨(1126,1127),[14]⟩,
  ⟨(1184,1188),[1, 3, 13]⟩,
  ⟨(1192,1196),[15]⟩,
  ⟨(1710,1713),[0, 2, 4, 5, 8, 10]⟩,
  ⟨(1718,1721),[16, 18]⟩,
  ⟨(1776,1782),[9, 11]⟩,
  ⟨(1784,1790),[17, 19, 22, 23, 25, 27]⟩,
  ⟨(2302,2307),[12]⟩,
  ⟨(2310,2315),[20, 24, 26]⟩,
  ⟨(2368,2376),[7]⟩,
  ⟨(2376,2384),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1338
