module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R415
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 329), (278, 279), (332, 334), (333, 330), (301, 298), (293, 290), (352, 352), (272, 272), (273, 272), (323, 319), (311, 307), (308, 310)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1210,1215),[8]⟩,
  ⟨(1213,1221),[1]⟩,
  ⟨(1215,1220),[26]⟩,
  ⟨(1222,1226),[3]⟩,
  ⟨(1451,1457),[25]⟩,
  ⟨(1497,1510),[16]⟩,
  ⟨(1500,1507),[14]⟩,
  ⟨(1578,1587),[6]⟩,
  ⟨(1581,1582),[2]⟩,
  ⟨(1584,1591),[18]⟩,
  ⟨(1617,1621),[7]⟩,
  ⟨(1623,1624),[0]⟩,
  ⟨(1799,1800),[22]⟩,
  ⟨(1827,1834),[10]⟩,
  ⟨(1877,1891),[5]⟩,
  ⟨(1881,1889),[19]⟩,
  ⟨(2050,2056),[23]⟩,
  ⟨(2093,2097),[28]⟩,
  ⟨(2134,2140),[27]⟩,
  ⟨(2139,2150),[20]⟩,
  ⟨(2168,2186),[12]⟩,
  ⟨(2171,2183),[11]⟩,
  ⟨(2172,2180),[9]⟩,
  ⟨(2177,2186),[4]⟩,
  ⟨(2454,2465),[24]⟩,
  ⟨(2465,2469),[15]⟩,
  ⟨(2491,2504),[13]⟩,
  ⟨(2498,2508),[21]⟩,
  ⟨(2524,2532),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R415
