module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R567
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 292), (230, 232), (313, 311), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (229, 227), (393, 395), (293, 294), (293, 294)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1106,1112),[14]⟩,
  ⟨(1124,1125),[6]⟩,
  ⟨(1172,1176),[1, 15]⟩,
  ⟨(1208,1210),[13]⟩,
  ⟨(1229,1232),[3]⟩,
  ⟨(1651,1652),[9, 22, 23]⟩,
  ⟨(1692,1700),[0, 2, 16]⟩,
  ⟨(1711,1712),[8]⟩,
  ⟨(1728,1734),[10]⟩,
  ⟨(1758,1764),[17]⟩,
  ⟨(1794,1798),[11, 25, 27]⟩,
  ⟨(1815,1820),[19]⟩,
  ⟨(1875,1880),[4, 5, 18]⟩,
  ⟨(2237,2240),[7]⟩,
  ⟨(2297,2300),[24]⟩,
  ⟨(2314,2322),[12, 26]⟩,
  ⟨(2401,2408),[21]⟩,
  ⟨(2461,2468),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R567
