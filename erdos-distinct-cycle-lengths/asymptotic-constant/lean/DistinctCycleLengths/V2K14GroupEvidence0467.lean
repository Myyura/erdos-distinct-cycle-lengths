module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R467
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 336), (276, 278), (348, 346), (328, 329), (256, 259), (296, 294), (320, 320), (336, 340), (280, 276), (256, 254), (336, 334), (344, 342)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1176),[3]⟩,
  ⟨(1190,1192),[26]⟩,
  ⟨(1204,1207),[1]⟩,
  ⟨(1206,1208),[8]⟩,
  ⟨(1544,1552),[6]⟩,
  ⟨(1552,1556),[16]⟩,
  ⟨(1572,1577),[14]⟩,
  ⟨(1586,1592),[25]⟩,
  ⟨(1603,1604),[0]⟩,
  ⟨(1604,1605),[18]⟩,
  ⟨(1607,1612),[7]⟩,
  ⟨(1620,1624),[2]⟩,
  ⟨(1823,1828),[5]⟩,
  ⟨(1840,1844),[19]⟩,
  ⟨(1854,1856),[22]⟩,
  ⟨(1895,1900),[10]⟩,
  ⟨(2066,2072),[12]⟩,
  ⟨(2083,2084),[4]⟩,
  ⟨(2087,2092),[11]⟩,
  ⟨(2124,2125),[23]⟩,
  ⟨(2136,2140),[20]⟩,
  ⟨(2142,2144),[9]⟩,
  ⟨(2153,2156),[27]⟩,
  ⟨(2170,2176),[28]⟩,
  ⟨(2504,2508),[15]⟩,
  ⟨(2505,2508),[24]⟩,
  ⟨(2511,2524),[13]⟩,
  ⟨(2532,2533),[21]⟩,
  ⟨(2641,2644),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R467
