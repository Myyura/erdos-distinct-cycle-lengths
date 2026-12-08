module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R936
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 270), (265, 261), (320, 315), (310, 305), (297, 292), (305, 300), (292, 288), (351, 345), (304, 299), (332, 328), (326, 321), (302, 298)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1203),[8]⟩,
  ⟨(1216,1235),[2]⟩,
  ⟨(1218,1237),[3]⟩,
  ⟨(1221,1241),[14]⟩,
  ⟨(1409,1431),[0]⟩,
  ⟨(1422,1446),[7]⟩,
  ⟨(1445,1468),[1]⟩,
  ⟨(1513,1535),[5]⟩,
  ⟨(1521,1547),[21]⟩,
  ⟨(1569,1594),[25]⟩,
  ⟨(1582,1606),[19]⟩,
  ⟨(1591,1615),[28]⟩,
  ⟨(1805,1834),[9]⟩,
  ⟨(1806,1834),[22]⟩,
  ⟨(1809,1838),[17]⟩,
  ⟨(1824,1852),[6]⟩,
  ⟨(2054,2087),[10]⟩,
  ⟨(2087,2118),[4]⟩,
  ⟨(2100,2133),[11]⟩,
  ⟨(2108,2142),[15]⟩,
  ⟨(2122,2154),[13]⟩,
  ⟨(2144,2179),[16]⟩,
  ⟨(2153,2188),[24]⟩,
  ⟨(2156,2189),[18]⟩,
  ⟨(2394,2431),[26]⟩,
  ⟨(2404,2442),[27]⟩,
  ⟨(2413,2451),[12]⟩,
  ⟨(2415,2453),[20]⟩,
  ⟨(2426,2465),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R936
