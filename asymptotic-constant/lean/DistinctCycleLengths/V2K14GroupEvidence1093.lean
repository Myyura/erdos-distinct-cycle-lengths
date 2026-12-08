module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1093
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 309), (279, 275), (303, 304), (279, 280), (303, 299), (303, 304), (303, 304), (303, 304), (279, 280), (284, 285), (279, 280), (279, 280)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1121,1125),[13]⟩,
  ⟨(1163,1164),[1]⟩,
  ⟨(1164,1168),[14]⟩,
  ⟨(1168,1169),[3]⟩,
  ⟨(1188,1192),[6, 15]⟩,
  ⟨(1722,1723),[9]⟩,
  ⟨(1727,1728),[11]⟩,
  ⟨(1742,1746),[22]⟩,
  ⟨(1746,1747),[2, 17, 23]⟩,
  ⟨(1746,1752),[0]⟩,
  ⟨(1746,1757),[8]⟩,
  ⟨(1751,1752),[10, 19, 25]⟩,
  ⟨(1751,1757),[5, 27]⟩,
  ⟨(1751,1762),[4]⟩,
  ⟨(1770,1771),[16]⟩,
  ⟨(1775,1786),[18]⟩,
  ⟨(2307,2309),[21]⟩,
  ⟨(2309,2317),[12]⟩,
  ⟨(2326,2328),[7]⟩,
  ⟨(2328,2341),[24]⟩,
  ⟨(2333,2336),[26]⟩,
  ⟨(2381,2389),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1093
