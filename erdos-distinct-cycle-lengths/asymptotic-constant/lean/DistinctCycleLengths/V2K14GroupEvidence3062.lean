module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3062
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(130, 144), (2, 42), (339, 345), (339, 345), (324, 364), (310, 350), (268, 272), (268, 272), (308, 264), (284, 288), (268, 272), (268, 272), (284, 288)]
def word : Nat → Nat := fun i => (masks0_114[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(918,1002),[0]⟩,
  ⟨(954,986),[14]⟩,
  ⟨(1096,1128),[21]⟩,
  ⟨(1104,1120),[13]⟩,
  ⟨(1317,1425),[3]⟩,
  ⟨(1331,1439),[1]⟩,
  ⟨(1454,1546),[12]⟩,
  ⟨(1498,1522),[7]⟩,
  ⟨(1601,1713),[2, 10]⟩,
  ⟨(1615,1727),[4, 8]⟩,
  ⟨(1625,1689),[17]⟩,
  ⟨(1639,1703),[15]⟩,
  ⟨(1640,1664),[20]⟩,
  ⟨(1885,2001),[9]⟩,
  ⟨(1899,2015),[11]⟩,
  ⟨(1909,1977),[16, 24]⟩,
  ⟨(1923,1991),[18, 22]⟩,
  ⟨(2014,2066),[19]⟩,
  ⟨(2034,2066),[6]⟩,
  ⟨(2193,2265),[23]⟩,
  ⟨(2207,2279),[25]⟩,
  ⟨(2384,2492),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3062
