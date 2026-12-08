module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R531
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 326), (260, 261), (353, 355), (313, 310), (297, 299), (265, 262), (315, 314), (251, 250), (302, 305), (337, 339), (287, 286), (319, 323)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1173),[1]⟩,
  ⟨(1205,1208),[26]⟩,
  ⟨(1215,1217),[3]⟩,
  ⟨(1231,1237),[8]⟩,
  ⟨(1407,1413),[16]⟩,
  ⟨(1409,1418),[14]⟩,
  ⟨(1424,1426),[25]⟩,
  ⟨(1523,1524),[6]⟩,
  ⟨(1534,1539),[2]⟩,
  ⟨(1580,1583),[18]⟩,
  ⟨(1610,1612),[7]⟩,
  ⟨(1613,1617),[0]⟩,
  ⟨(1746,1747),[22]⟩,
  ⟨(1810,1811),[10]⟩,
  ⟨(1832,1835),[19]⟩,
  ⟨(1867,1868),[5]⟩,
  ⟨(2023,2026),[23]⟩,
  ⟨(2098,2100),[20]⟩,
  ⟨(2109,2119),[28]⟩,
  ⟨(2115,2116),[12]⟩,
  ⟨(2117,2121),[11]⟩,
  ⟨(2122,2124),[4]⟩,
  ⟨(2127,2130),[9]⟩,
  ⟨(2188,2197),[27]⟩,
  ⟨(2373,2374),[15]⟩,
  ⟨(2397,2399),[24]⟩,
  ⟨(2409,2411),[21]⟩,
  ⟨(2426,2432),[17]⟩,
  ⟨(2505,2506),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R531
