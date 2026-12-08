module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R416
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(328, 326), (280, 281), (336, 338), (328, 325), (296, 293), (288, 285), (352, 352), (272, 272), (272, 271), (316, 312), (304, 300), (312, 314)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1208),[1]⟩,
  ⟨(1203,1208),[8]⟩,
  ⟨(1207,1212),[26]⟩,
  ⟨(1216,1220),[3]⟩,
  ⟨(1442,1448),[25]⟩,
  ⟨(1475,1488),[16]⟩,
  ⟨(1489,1496),[14]⟩,
  ⟨(1563,1572),[6]⟩,
  ⟨(1573,1580),[18]⟩,
  ⟨(1584,1585),[2]⟩,
  ⟨(1612,1616),[7]⟩,
  ⟨(1623,1624),[0]⟩,
  ⟨(1799,1800),[22]⟩,
  ⟨(1817,1824),[10]⟩,
  ⟨(1854,1868),[5]⟩,
  ⟨(1868,1876),[19]⟩,
  ⟨(2042,2048),[23]⟩,
  ⟨(2088,2092),[28]⟩,
  ⟨(2121,2132),[20]⟩,
  ⟨(2126,2132),[27]⟩,
  ⟨(2138,2156),[12]⟩,
  ⟨(2152,2164),[11]⟩,
  ⟨(2160,2168),[9]⟩,
  ⟨(2163,2172),[4]⟩,
  ⟨(2437,2448),[24]⟩,
  ⟨(2460,2464),[15]⟩,
  ⟨(2471,2484),[13]⟩,
  ⟨(2482,2492),[21]⟩,
  ⟨(2512,2520),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R416
