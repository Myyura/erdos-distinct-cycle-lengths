module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R546
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 302), (284, 285), (284, 285), (284, 285), (284, 281), (284, 285), (284, 285), (284, 285), (284, 285), (300, 302), (300, 302), (284, 285), (284, 285), (300, 302), (300, 302)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1170),[0]⟩,
  ⟨(1168,1174),[2, 27, 28, 42]⟩,
  ⟨(1420,1421),[3]⟩,
  ⟨(1420,1425),[7]⟩,
  ⟨(1736,1740),[1, 29]⟩,
  ⟨(1736,1744),[14, 26, 41]⟩,
  ⟨(2020,2025),[6, 8, 9, 17, 22, 23, 31, 36, 37, 43]⟩,
  ⟨(2020,2029),[4, 5, 10, 18, 19, 21, 32, 33, 35, 47]⟩,
  ⟨(2304,2310),[15, 25, 30]⟩,
  ⟨(2304,2314),[12, 40]⟩,
  ⟨(2620,2629),[20, 34, 46, 48, 49]⟩,
  ⟨(2620,2633),[24, 38, 44, 45, 50]⟩,
  ⟨(2872,2880),[13, 16, 39, 51]⟩,
  ⟨(2872,2884),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R546
