module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1524
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 299), (293, 298), (304, 293), (346, 341), (270, 271), (330, 335), (282, 276), (317, 318), (295, 299), (291, 293), (334, 331), (276, 273)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1187),[8]⟩,
  ⟨(1185,1186),[26]⟩,
  ⟨(1197,1199),[1]⟩,
  ⟨(1218,1219),[3]⟩,
  ⟨(1412,1432),[0]⟩,
  ⟨(1471,1489),[2]⟩,
  ⟨(1508,1513),[6]⟩,
  ⟨(1508,1527),[7]⟩,
  ⟨(1544,1558),[18]⟩,
  ⟨(1552,1556),[25]⟩,
  ⟨(1586,1591),[14]⟩,
  ⟨(1596,1597),[16]⟩,
  ⟨(1772,1782),[19]⟩,
  ⟨(1819,1821),[22]⟩,
  ⟨(1822,1829),[5]⟩,
  ⟨(1841,1844),[10]⟩,
  ⟨(2042,2045),[4]⟩,
  ⟨(2046,2053),[27]⟩,
  ⟨(2081,2093),[23]⟩,
  ⟨(2105,2110),[28]⟩,
  ⟨(2109,2124),[9]⟩,
  ⟨(2137,2141),[11]⟩,
  ⟨(2145,2155),[20]⟩,
  ⟨(2146,2148),[12]⟩,
  ⟨(2405,2418),[15]⟩,
  ⟨(2422,2432),[24]⟩,
  ⟨(2429,2439),[21]⟩,
  ⟨(2464,2476),[13]⟩,
  ⟨(2466,2489),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1524
