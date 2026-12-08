module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R964
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(287, 287), (280, 281), (280, 281), (280, 281), (280, 281), (287, 287), (280, 281), (287, 287), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (287, 287), (287, 287)]
def word : Nat → Nat := fun i => (masks0_142[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1127,1130),[7, 46]⟩,
  ⟨(1134,1136),[0, 2, 35]⟩,
  ⟨(1407,1411),[3, 14]⟩,
  ⟨(1687,1692),[8, 45]⟩,
  ⟨(1694,1698),[1]⟩,
  ⟨(1701,1704),[27, 28]⟩,
  ⟨(1967,1973),[36, 47]⟩,
  ⟨(1974,1979),[10, 11, 12, 21, 22, 23, 31, 32, 33, 40, 41, 42]⟩,
  ⟨(1981,1985),[4, 5, 6, 15, 16, 17]⟩,
  ⟨(2247,2254),[9, 44]⟩,
  ⟨(2261,2266),[26, 29]⟩,
  ⟨(2268,2272),[19]⟩,
  ⟨(2541,2547),[37, 38, 39, 48, 49, 50]⟩,
  ⟨(2548,2553),[13, 24, 34, 43]⟩,
  ⟨(2800,2810),[51]⟩,
  ⟨(2821,2828),[25, 30]⟩,
  ⟨(2828,2834),[18, 20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R964
