module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R362
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 298), (284, 285), (284, 285), (284, 285), (300, 297), (284, 285), (284, 285), (284, 285), (284, 285), (296, 298), (296, 298), (284, 285), (284, 285), (296, 298), (296, 298)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1166),[2, 27, 28, 42]⟩,
  ⟨(1176,1178),[0]⟩,
  ⟨(1420,1425),[7]⟩,
  ⟨(1436,1437),[3]⟩,
  ⟨(1728,1736),[14, 26, 41]⟩,
  ⟨(1744,1748),[1, 29]⟩,
  ⟨(2012,2021),[4, 5, 10, 18, 19, 21, 32, 33, 35, 47]⟩,
  ⟨(2028,2033),[6, 8, 9, 17, 22, 23, 31, 36, 37, 43]⟩,
  ⟨(2296,2306),[12, 40]⟩,
  ⟨(2312,2318),[15, 25, 30]⟩,
  ⟨(2604,2617),[24, 38, 44, 45, 50]⟩,
  ⟨(2620,2629),[20, 34, 46, 48, 49]⟩,
  ⟨(2864,2876),[11]⟩,
  ⟨(2880,2888),[13, 16, 39, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R362
