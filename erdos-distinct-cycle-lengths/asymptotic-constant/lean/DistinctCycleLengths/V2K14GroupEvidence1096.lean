module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1096
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 282), (279, 291), (308, 286), (264, 254), (296, 322), (325, 327), (312, 314), (280, 282), (312, 314), (299, 306), (329, 331), (357, 347)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1226),[1]⟩,
  ⟨(1203,1216),[26]⟩,
  ⟨(1210,1211),[3]⟩,
  ⟨(1229,1237),[8]⟩,
  ⟨(1410,1431),[18]⟩,
  ⟨(1428,1436),[14]⟩,
  ⟨(1450,1476),[7]⟩,
  ⟨(1494,1516),[16]⟩,
  ⟨(1551,1553),[0]⟩,
  ⟨(1569,1585),[2]⟩,
  ⟨(1601,1603),[25]⟩,
  ⟨(1622,1625),[6]⟩,
  ⟨(1808,1825),[19]⟩,
  ⟨(1814,1816),[22]⟩,
  ⟨(1819,1821),[10]⟩,
  ⟨(1837,1854),[5]⟩,
  ⟨(2055,2072),[20]⟩,
  ⟨(2071,2088),[11]⟩,
  ⟨(2100,2112),[9]⟩,
  ⟨(2129,2165),[23]⟩,
  ⟨(2132,2139),[27]⟩,
  ⟨(2137,2168),[12]⟩,
  ⟨(2148,2189),[4]⟩,
  ⟨(2157,2164),[28]⟩,
  ⟨(2400,2407),[21]⟩,
  ⟨(2421,2423),[15]⟩,
  ⟨(2423,2455),[17]⟩,
  ⟨(2442,2458),[24]⟩,
  ⟨(2447,2474),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1096
