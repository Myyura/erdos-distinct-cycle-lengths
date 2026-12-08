module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R263
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(340, 341), (279, 280), (273, 272), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (270, 268), (366, 368), (279, 280), (279, 280)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1120),[1, 15]⟩,
  ⟨(1161,1162),[6]⟩,
  ⟨(1177,1181),[14]⟩,
  ⟨(1194,1196),[13]⟩,
  ⟨(1197,1200),[3]⟩,
  ⟨(1659,1660),[9, 22, 23]⟩,
  ⟨(1674,1680),[17]⟩,
  ⟨(1720,1721),[8]⟩,
  ⟨(1735,1741),[0, 2, 16]⟩,
  ⟨(1752,1756),[11, 25, 27]⟩,
  ⟨(1755,1760),[19]⟩,
  ⟨(1813,1817),[10]⟩,
  ⟨(1816,1821),[4, 5, 18]⟩,
  ⟨(2217,2220),[7]⟩,
  ⟨(2278,2281),[24]⟩,
  ⟨(2313,2320),[21]⟩,
  ⟨(2371,2377),[12, 26]⟩,
  ⟨(2374,2381),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R263
