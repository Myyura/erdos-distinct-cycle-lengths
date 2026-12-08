module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R774
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 270), (320, 315), (265, 261), (297, 292), (310, 305), (351, 345), (302, 298), (305, 300), (292, 288), (304, 299), (332, 328), (326, 321)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1203),[26]⟩,
  ⟨(1206,1225),[8]⟩,
  ⟨(1218,1237),[1]⟩,
  ⟨(1220,1240),[3]⟩,
  ⟨(1409,1431),[7]⟩,
  ⟨(1422,1446),[18]⟩,
  ⟨(1455,1478),[0]⟩,
  ⟨(1522,1548),[14]⟩,
  ⟨(1523,1545),[2]⟩,
  ⟨(1570,1595),[16]⟩,
  ⟨(1582,1606),[25]⟩,
  ⟨(1591,1615),[6]⟩,
  ⟨(1807,1835),[22]⟩,
  ⟨(1808,1837),[5]⟩,
  ⟨(1814,1842),[10]⟩,
  ⟨(1815,1844),[19]⟩,
  ⟨(2044,2077),[27]⟩,
  ⟨(2087,2118),[9]⟩,
  ⟨(2100,2133),[20]⟩,
  ⟨(2107,2141),[11]⟩,
  ⟨(2112,2144),[28]⟩,
  ⟨(2144,2179),[23]⟩,
  ⟨(2153,2188),[4]⟩,
  ⟨(2155,2188),[12]⟩,
  ⟨(2395,2432),[24]⟩,
  ⟨(2404,2442),[13]⟩,
  ⟨(2415,2453),[17]⟩,
  ⟨(2423,2461),[21]⟩,
  ⟨(2437,2476),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R774
