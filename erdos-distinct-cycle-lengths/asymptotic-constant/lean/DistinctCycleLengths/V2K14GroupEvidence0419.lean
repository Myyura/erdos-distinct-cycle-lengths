module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R419
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 298), (279, 278), (325, 322), (299, 298), (305, 306), (296, 300), (347, 350), (271, 270), (291, 294), (289, 290), (323, 326), (352, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1190),[3]⟩,
  ⟨(1198,1204),[26]⟩,
  ⟨(1204,1208),[1]⟩,
  ⟨(1247,1250),[8]⟩,
  ⟨(1442,1444),[14]⟩,
  ⟨(1478,1481),[18]⟩,
  ⟨(1494,1500),[16]⟩,
  ⟨(1533,1542),[25]⟩,
  ⟨(1559,1562),[7]⟩,
  ⟨(1607,1618),[6]⟩,
  ⟨(1626,1628),[0, 2]⟩,
  ⟨(1809,1814),[22]⟩,
  ⟨(1835,1842),[5]⟩,
  ⟨(1841,1846),[10]⟩,
  ⟨(1863,1866),[19]⟩,
  ⟨(2090,2091),[20]⟩,
  ⟨(2091,2098),[23]⟩,
  ⟨(2098,2108),[11]⟩,
  ⟨(2130,2132),[27, 28]⟩,
  ⟨(2150,2164),[12]⟩,
  ⟨(2165,2174),[4]⟩,
  ⟨(2169,2174),[9]⟩,
  ⟨(2455,2466),[24]⟩,
  ⟨(2457,2462),[21]⟩,
  ⟨(2472,2480),[13]⟩,
  ⟨(2474,2476),[15]⟩,
  ⟨(2510,2516),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R419
