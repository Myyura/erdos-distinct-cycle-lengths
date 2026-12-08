module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R264
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(343, 344), (281, 282), (279, 278), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (278, 276), (368, 370), (281, 282), (281, 282)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1128),[1, 15]⟩,
  ⟨(1180,1181),[6]⟩,
  ⟨(1186,1190),[14]⟩,
  ⟨(1208,1210),[13]⟩,
  ⟨(1209,1212),[3]⟩,
  ⟨(1681,1682),[9, 22, 23]⟩,
  ⟨(1686,1692),[17]⟩,
  ⟨(1743,1744),[8]⟩,
  ⟨(1748,1754),[0, 2, 16]⟩,
  ⟨(1770,1774),[11, 25, 27]⟩,
  ⟨(1771,1776),[19]⟩,
  ⟨(1832,1836),[10]⟩,
  ⟨(1833,1838),[4, 5, 18]⟩,
  ⟨(2243,2246),[7]⟩,
  ⟨(2305,2308),[24]⟩,
  ⟨(2333,2340),[21]⟩,
  ⟨(2394,2400),[12, 26]⟩,
  ⟨(2395,2402),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R264
