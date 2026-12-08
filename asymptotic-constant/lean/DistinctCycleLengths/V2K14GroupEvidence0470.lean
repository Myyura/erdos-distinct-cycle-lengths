module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R470
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 280), (312, 314), (279, 277), (288, 289), (304, 307), (367, 365), (320, 320), (321, 325), (271, 267), (271, 269), (303, 301), (351, 349)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1181,1183),[26]⟩,
  ⟨(1199,1202),[1]⟩,
  ⟨(1212,1214),[8]⟩,
  ⟨(1225,1229),[3]⟩,
  ⟨(1433,1438),[7]⟩,
  ⟨(1439,1440),[18]⟩,
  ⟨(1533,1534),[0]⟩,
  ⟨(1561,1565),[2]⟩,
  ⟨(1568,1573),[14]⟩,
  ⟨(1583,1587),[16]⟩,
  ⟨(1604,1612),[6]⟩,
  ⟨(1607,1613),[25]⟩,
  ⟨(1799,1804),[5]⟩,
  ⟨(1800,1805),[10]⟩,
  ⟨(1855,1859),[19]⟩,
  ⟨(1868,1870),[22]⟩,
  ⟨(2074,2077),[27]⟩,
  ⟨(2075,2077),[9]⟩,
  ⟨(2078,2082),[20]⟩,
  ⟨(2102,2108),[28]⟩,
  ⟨(2104,2109),[11]⟩,
  ⟨(2118,2124),[12]⟩,
  ⟨(2204,2205),[4]⟩,
  ⟨(2206,2207),[23]⟩,
  ⟨(2397,2410),[13]⟩,
  ⟨(2442,2445),[24]⟩,
  ⟨(2446,2447),[21]⟩,
  ⟨(2506,2509),[17]⟩,
  ⟨(2542,2546),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R470
