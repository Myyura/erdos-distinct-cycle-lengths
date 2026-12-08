module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1060
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 296), (253, 251), (336, 360), (310, 328), (304, 304), (265, 288), (342, 348), (308, 256), (240, 242), (294, 342), (321, 320), (338, 320)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1148,1241),[3]⟩,
  ⟨(1171,1177),[1]⟩,
  ⟨(1184,1188),[26]⟩,
  ⟨(1192,1194),[8]⟩,
  ⟨(1419,1435),[14]⟩,
  ⟨(1426,1472),[25]⟩,
  ⟨(1496,1508),[16]⟩,
  ⟨(1527,1574),[7]⟩,
  ⟨(1547,1582),[18]⟩,
  ⟨(1560,1618),[6]⟩,
  ⟨(1590,1599),[2]⟩,
  ⟨(1619,1628),[0]⟩,
  ⟨(1744,1745),[22]⟩,
  ⟨(1757,1761),[10]⟩,
  ⟨(1819,1910),[5]⟩,
  ⟨(1896,1898),[19]⟩,
  ⟨(1957,2007),[23]⟩,
  ⟨(2003,2095),[11]⟩,
  ⟨(2076,2172),[12]⟩,
  ⟨(2090,2091),[28]⟩,
  ⟨(2095,2149),[4]⟩,
  ⟨(2106,2153),[9]⟩,
  ⟨(2119,2120),[27]⟩,
  ⟨(2126,2161),[20]⟩,
  ⟨(2403,2496),[13]⟩,
  ⟨(2414,2415),[24]⟩,
  ⟨(2455,2456),[15]⟩,
  ⟨(2461,2465),[21]⟩,
  ⟨(2516,2519),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1060
