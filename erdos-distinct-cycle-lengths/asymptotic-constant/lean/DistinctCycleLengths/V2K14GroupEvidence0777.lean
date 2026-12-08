module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R777
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(340, 338), (334, 331), (340, 338), (264, 267), (276, 277), (310, 307), (322, 322), (254, 254), (350, 352), (234, 234), (300, 298), (324, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1162),[26]⟩,
  ⟨(1210,1218),[3]⟩,
  ⟨(1214,1218),[8]⟩,
  ⟨(1244,1250),[1]⟩,
  ⟨(1403,1404),[16]⟩,
  ⟨(1431,1432),[18]⟩,
  ⟨(1483,1490),[6]⟩,
  ⟨(1497,1502),[14]⟩,
  ⟨(1533,1538),[25]⟩,
  ⟨(1597,1602),[0]⟩,
  ⟨(1611,1620),[2]⟩,
  ⟨(1616,1617),[7]⟩,
  ⟨(1674,1676),[19]⟩,
  ⟨(1792,1800),[5]⟩,
  ⟨(1904,1910),[22]⟩,
  ⟨(1908,1912),[10]⟩,
  ⟨(1999,2002),[20]⟩,
  ⟨(2056,2057),[12]⟩,
  ⟨(2115,2118),[27]⟩,
  ⟨(2129,2136),[28]⟩,
  ⟨(2131,2140),[4]⟩,
  ⟨(2151,2154),[11]⟩,
  ⟨(2181,2188),[23]⟩,
  ⟨(2185,2186),[9]⟩,
  ⟨(2366,2372),[21]⟩,
  ⟨(2418,2424),[15]⟩,
  ⟨(2446,2454),[17]⟩,
  ⟨(2456,2462),[13]⟩,
  ⟨(2486,2492),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R777
