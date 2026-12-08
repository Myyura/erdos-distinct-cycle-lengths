module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1104
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 279), (275, 277), (311, 301), (323, 325), (275, 277), (275, 277), (275, 277), (275, 277), (251, 253), (294, 291), (282, 279), (275, 277), (275, 277), (330, 327), (282, 279)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1126),[42]⟩,
  ⟨(1136,1138),[2]⟩,
  ⟨(1136,1150),[0]⟩,
  ⟨(1160,1162),[27]⟩,
  ⟨(1172,1174),[28]⟩,
  ⟨(1399,1409),[7]⟩,
  ⟨(1409,1411),[3]⟩,
  ⟨(1640,1642),[26]⟩,
  ⟨(1712,1714),[14]⟩,
  ⟨(1714,1724),[1]⟩,
  ⟨(1724,1726),[41]⟩,
  ⟨(1750,1760),[29]⟩,
  ⟨(1915,1919),[21]⟩,
  ⟨(1927,1931),[35]⟩,
  ⟨(1939,1943),[4]⟩,
  ⟨(1943,1951),[22]⟩,
  ⟨(1955,1963),[36]⟩,
  ⟨(1963,1967),[5]⟩,
  ⟨(1975,1979),[47]⟩,
  ⟨(1979,1987),[43]⟩,
  ⟨(1987,1991),[18]⟩,
  ⟨(1991,1999),[6, 8]⟩,
  ⟨(1999,2003),[32]⟩,
  ⟨(2011,2015),[19]⟩,
  ⟨(2015,2023),[17, 23]⟩,
  ⟨(2023,2027),[33]⟩,
  ⟨(2027,2035),[31, 37]⟩,
  ⟨(2035,2039),[10]⟩,
  ⟨(2063,2071),[9]⟩,
  ⟨(2202,2208),[40]⟩,
  ⟨(2220,2226),[25]⟩,
  ⟨(2292,2298),[15]⟩,
  ⟨(2310,2316),[12]⟩,
  ⟨(2328,2334),[30]⟩,
  ⟨(2513,2515),[44]⟩,
  ⟨(2537,2539),[45]⟩,
  ⟨(2549,2551),[24]⟩,
  ⟨(2561,2563),[38]⟩,
  ⟨(2561,2575),[46, 48]⟩,
  ⟨(2597,2611),[20]⟩,
  ⟨(2609,2611),[50]⟩,
  ⟨(2609,2623),[34]⟩,
  ⟨(2633,2647),[49]⟩,
  ⟨(2786,2788),[39]⟩,
  ⟨(2788,2798),[11]⟩,
  ⟨(2834,2836),[51]⟩,
  ⟨(2870,2872),[16]⟩,
  ⟨(2894,2896),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1104
