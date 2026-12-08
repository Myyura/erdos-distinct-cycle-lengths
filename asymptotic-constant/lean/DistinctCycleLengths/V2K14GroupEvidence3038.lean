module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3038
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 144), (363, 320), (363, 320), (2, 14), (268, 272), (268, 272), (336, 348), (327, 339), (284, 288), (268, 272), (268, 272), (296, 288), (284, 288)]
def word : Nat → Nat := fun i => (masks0_113[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(928,1010),[0]⟩,
  ⟨(947,975),[14]⟩,
  ⟨(1116,1120),[2, 25]⟩,
  ⟨(1361,1370),[3]⟩,
  ⟨(1370,1379),[7]⟩,
  ⟨(1472,1558),[1]⟩,
  ⟨(1495,1519),[13]⟩,
  ⟨(1640,1664),[24]⟩,
  ⟨(1649,1654),[4, 19]⟩,
  ⟨(1649,1666),[5]⟩,
  ⟨(1658,1663),[8, 15]⟩,
  ⟨(1658,1675),[9]⟩,
  ⟨(1937,1938),[20]⟩,
  ⟨(1937,1950),[6, 21]⟩,
  ⟨(1946,1947),[16]⟩,
  ⟨(1946,1959),[10, 17]⟩,
  ⟨(2016,2082),[23]⟩,
  ⟨(2019,2063),[12]⟩,
  ⟨(2225,2234),[22]⟩,
  ⟨(2234,2243),[18]⟩,
  ⟨(2415,2461),[11]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3038
