module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1259
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 307), (308, 289), (314, 307), (317, 298), (194, 213), (194, 220), (182, 208), (312, 307), (307, 300), (306, 291), (314, 309), (312, 307), (319, 307), (312, 307), (318, 295)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1185,1245),[28]⟩,
  ⟨(1196,1242),[41]⟩,
  ⟨(1209,1256),[4]⟩,
  ⟨(1216,1261),[14]⟩,
  ⟨(1221,1243),[9]⟩,
  ⟨(1221,1259),[15]⟩,
  ⟨(1623,1632),[16]⟩,
  ⟨(1626,1628),[2]⟩,
  ⟨(1626,1630),[44]⟩,
  ⟨(1627,1642),[51]⟩,
  ⟨(1629,1630),[0, 30]⟩,
  ⟨(1629,1636),[1]⟩,
  ⟨(1629,1638),[11]⟩,
  ⟨(1634,1643),[7]⟩,
  ⟨(1635,1636),[35]⟩,
  ⟨(1635,1649),[3]⟩,
  ⟨(1638,1642),[19]⟩,
  ⟨(2201,2246),[29]⟩,
  ⟨(2212,2243),[42]⟩,
  ⟨(2220,2252),[32]⟩,
  ⟨(2231,2249),[45]⟩,
  ⟨(2231,2267),[39]⟩,
  ⟨(2233,2247),[8]⟩,
  ⟨(2233,2257),[31]⟩,
  ⟨(2233,2259),[18]⟩,
  ⟨(2237,2245),[49]⟩,
  ⟨(2238,2266),[12]⟩,
  ⟨(2238,2272),[34]⟩,
  ⟨(2243,2260),[17]⟩,
  ⟨(2244,2261),[24]⟩,
  ⟨(2245,2248),[5]⟩,
  ⟨(2245,2258),[38]⟩,
  ⟨(2245,2260),[25]⟩,
  ⟨(2245,2271),[6]⟩,
  ⟨(2246,2249),[46]⟩,
  ⟨(2249,2257),[27]⟩,
  ⟨(2250,2265),[22]⟩,
  ⟨(2251,2258),[10]⟩,
  ⟨(2254,2255),[43]⟩,
  ⟨(2254,2256),[13]⟩,
  ⟨(2260,2261),[48]⟩,
  ⟨(2822,2875),[37]⟩,
  ⟨(2827,2871),[40]⟩,
  ⟨(2833,2872),[50]⟩,
  ⟨(2838,2868),[53]⟩,
  ⟨(2840,2876),[36]⟩,
  ⟨(2840,2878),[23]⟩,
  ⟨(2845,2897),[26]⟩,
  ⟨(2852,2877),[33]⟩,
  ⟨(2852,2879),[20]⟩,
  ⟨(2852,2902),[21]⟩,
  ⟨(2856,2892),[52]⟩,
  ⟨(2863,2897),[47]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 54 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 54 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1259
