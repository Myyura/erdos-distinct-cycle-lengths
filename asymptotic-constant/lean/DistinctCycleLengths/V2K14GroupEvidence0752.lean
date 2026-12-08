module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R752
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(337, 339), (269, 270), (335, 334), (321, 323), (287, 289), (350, 352), (338, 338), (322, 322), (271, 273), (252, 252), (307, 305), (301, 300)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1185),[8]⟩,
  ⟨(1183,1185),[26]⟩,
  ⟨(1200,1203),[1]⟩,
  ⟨(1206,1208),[3]⟩,
  ⟨(1547,1548),[6]⟩,
  ⟨(1547,1550),[2]⟩,
  ⟨(1551,1552),[25]⟩,
  ⟨(1567,1570),[18]⟩,
  ⟨(1587,1591),[16]⟩,
  ⟨(1598,1600),[0]⟩,
  ⟨(1599,1606),[14]⟩,
  ⟨(1602,1607),[7]⟩,
  ⟨(1806,1810),[10]⟩,
  ⟨(1821,1824),[19]⟩,
  ⟨(1868,1871),[5]⟩,
  ⟨(1885,1889),[22]⟩,
  ⟨(2056,2057),[28]⟩,
  ⟨(2093,2095),[20]⟩,
  ⟨(2105,2109),[27]⟩,
  ⟨(2126,2132),[12]⟩,
  ⟨(2128,2132),[9]⟩,
  ⟨(2134,2140),[4]⟩,
  ⟨(2137,2145),[23]⟩,
  ⟨(2138,2147),[11]⟩,
  ⟨(2447,2449),[21]⟩,
  ⟨(2474,2478),[13]⟩,
  ⟨(2523,2528),[15]⟩,
  ⟨(2547,2552),[24]⟩,
  ⟨(2611,2613),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R752
