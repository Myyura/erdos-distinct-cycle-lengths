module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R984
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 294), (307, 320), (304, 313), (256, 248), (308, 287), (312, 312), (317, 331), (296, 292), (307, 315), (288, 288), (316, 314), (364, 358)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1208,1226),[26]⟩,
  ⟨(1208,1235),[8]⟩,
  ⟨(1211,1233),[3]⟩,
  ⟨(1215,1227),[1]⟩,
  ⟨(1435,1440),[18]⟩,
  ⟨(1453,1488),[16]⟩,
  ⟨(1466,1467),[14]⟩,
  ⟨(1480,1501),[7]⟩,
  ⟨(1583,1589),[0]⟩,
  ⟨(1591,1595),[25]⟩,
  ⟨(1597,1603),[6]⟩,
  ⟨(1608,1636),[2]⟩,
  ⟨(1804,1829),[19]⟩,
  ⟨(1808,1824),[5]⟩,
  ⟨(1843,1883),[22]⟩,
  ⟨(1846,1849),[10]⟩,
  ⟨(2062,2075),[20]⟩,
  ⟨(2083,2108),[11]⟩,
  ⟨(2095,2104),[12]⟩,
  ⟨(2115,2128),[9]⟩,
  ⟨(2147,2163),[27]⟩,
  ⟨(2178,2190),[23]⟩,
  ⟨(2182,2200),[28]⟩,
  ⟨(2190,2192),[4]⟩,
  ⟨(2440,2445),[21]⟩,
  ⟨(2442,2443),[13]⟩,
  ⟨(2456,2458),[24]⟩,
  ⟨(2461,2462),[17]⟩,
  ⟨(2461,2464),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R984
