module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1151
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 270), (265, 261), (320, 315), (310, 305), (297, 292), (305, 276), (292, 336), (351, 369), (304, 299), (332, 327), (326, 321), (302, 298)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1203,1209),[8]⟩,
  ⟨(1216,1235),[2]⟩,
  ⟨(1217,1237),[3]⟩,
  ⟨(1221,1241),[14]⟩,
  ⟨(1398,1446),[7]⟩,
  ⟨(1431,1457),[0]⟩,
  ⟨(1468,1493),[1]⟩,
  ⟨(1535,1560),[5]⟩,
  ⟨(1545,1547),[21]⟩,
  ⟨(1592,1594),[25]⟩,
  ⟨(1606,1629),[19]⟩,
  ⟨(1614,1615),[28]⟩,
  ⟨(1808,1838),[17]⟩,
  ⟨(1823,1852),[6]⟩,
  ⟨(1829,1834),[9]⟩,
  ⟨(1834,1878),[22]⟩,
  ⟨(2030,2087),[10]⟩,
  ⟨(2075,2133),[11]⟩,
  ⟨(2097,2154),[13]⟩,
  ⟨(2118,2134),[4]⟩,
  ⟨(2142,2156),[15]⟩,
  ⟨(2177,2188),[24]⟩,
  ⟨(2179,2192),[16]⟩,
  ⟨(2189,2203),[18]⟩,
  ⟨(2414,2453),[20]⟩,
  ⟨(2431,2465),[26]⟩,
  ⟨(2436,2451),[12]⟩,
  ⟨(2442,2475),[27]⟩,
  ⟨(2465,2498),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1151
