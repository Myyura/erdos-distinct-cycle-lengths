module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1547
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 281), (301, 294), (282, 286), (266, 262), (316, 323), (321, 330), (304, 320), (308, 302), (317, 313), (306, 303), (330, 328), (348, 340)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1210,1213),[3]⟩,
  ⟨(1224,1226),[1]⟩,
  ⟨(1235,1238),[26]⟩,
  ⟨(1238,1247),[8]⟩,
  ⟨(1434,1439),[18]⟩,
  ⟨(1446,1462),[7]⟩,
  ⟨(1469,1473),[14]⟩,
  ⟨(1527,1550),[0]⟩,
  ⟨(1541,1545),[16]⟩,
  ⟨(1565,1568),[2]⟩,
  ⟨(1609,1621),[6]⟩,
  ⟨(1613,1624),[25]⟩,
  ⟨(1818,1839),[10]⟩,
  ⟨(1832,1851),[5]⟩,
  ⟨(1833,1845),[22]⟩,
  ⟨(1848,1850),[19]⟩,
  ⟨(2092,2103),[11]⟩,
  ⟨(2098,2109),[20]⟩,
  ⟨(2116,2126),[9]⟩,
  ⟨(2148,2154),[27]⟩,
  ⟨(2160,2179),[12]⟩,
  ⟨(2166,2192),[28]⟩,
  ⟨(2173,2191),[4]⟩,
  ⟨(2183,2188),[23]⟩,
  ⟨(2430,2440),[21]⟩,
  ⟨(2436,2449),[17]⟩,
  ⟨(2443,2447),[13]⟩,
  ⟨(2446,2457),[15]⟩,
  ⟨(2455,2483),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1547
