module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R755
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 296), (288, 289), (288, 289), (288, 289), (288, 289), (288, 289), (288, 289), (288, 289), (288, 289), (288, 289), (298, 298), (287, 287)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1151,1154),[15]⟩,
  ⟨(1152,1156),[3]⟩,
  ⟨(1160,1163),[6, 14]⟩,
  ⟨(1161,1163),[13]⟩,
  ⟨(1162,1165),[1]⟩,
  ⟨(1727,1732),[11, 19]⟩,
  ⟨(1728,1734),[22, 25]⟩,
  ⟨(1735,1739),[0, 4]⟩,
  ⟨(1736,1741),[10, 18]⟩,
  ⟨(1737,1741),[9, 17]⟩,
  ⟨(1738,1743),[23, 27]⟩,
  ⟨(1745,1748),[2, 5]⟩,
  ⟨(1746,1750),[8, 16]⟩,
  ⟨(2303,2310),[7]⟩,
  ⟨(2311,2317),[26]⟩,
  ⟨(2313,2319),[21]⟩,
  ⟨(2321,2326),[24]⟩,
  ⟨(2322,2328),[12, 20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R755
