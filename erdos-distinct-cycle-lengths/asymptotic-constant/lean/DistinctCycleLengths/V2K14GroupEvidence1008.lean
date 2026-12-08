module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1008
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 247), (294, 295), (270, 271), (294, 271), (324, 318), (289, 311), (251, 247), (288, 295), (287, 286), (294, 295), (298, 295), (294, 295), (246, 259), (250, 263), (314, 295)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1109),[6]⟩,
  ⟨(1119,1139),[28]⟩,
  ⟨(1131,1138),[12]⟩,
  ⟨(1139,1141),[0]⟩,
  ⟨(1143,1152),[3]⟩,
  ⟨(1402,1407),[25]⟩,
  ⟨(1417,1419),[26]⟩,
  ⟨(1638,1642),[15]⟩,
  ⟨(1686,1706),[29]⟩,
  ⟨(1692,1695),[32]⟩,
  ⟨(1697,1707),[18]⟩,
  ⟨(1748,1753),[7]⟩,
  ⟨(1913,1937),[2]⟩,
  ⟨(1915,1956),[24]⟩,
  ⟨(1923,1925),[17]⟩,
  ⟨(1924,1925),[5]⟩,
  ⟨(1934,1980),[16]⟩,
  ⟨(1936,1979),[4]⟩,
  ⟨(1936,1980),[27]⟩,
  ⟨(1937,1938),[34]⟩,
  ⟨(1937,1956),[9]⟩,
  ⟨(1944,1948),[11]⟩,
  ⟨(1948,1968),[1]⟩,
  ⟨(1960,1997),[49]⟩,
  ⟨(1960,1999),[35]⟩,
  ⟨(1979,2021),[42]⟩,
  ⟨(1981,2020),[30]⟩,
  ⟨(2020,2021),[50]⟩,
  ⟨(2032,2044),[46]⟩,
  ⟨(2032,2062),[21]⟩,
  ⟨(2055,2105),[47]⟩,
  ⟨(2056,2063),[40]⟩,
  ⟨(2185,2187),[44]⟩,
  ⟨(2204,2211),[22]⟩,
  ⟨(2259,2262),[33]⟩,
  ⟨(2293,2320),[36]⟩,
  ⟨(2342,2346),[19]⟩,
  ⟨(2457,2497),[10]⟩,
  ⟨(2469,2486),[8]⟩,
  ⟨(2502,2538),[37]⟩,
  ⟨(2537,2544),[31]⟩,
  ⟨(2538,2542),[43]⟩,
  ⟨(2550,2583),[14]⟩,
  ⟨(2561,2563),[38]⟩,
  ⟨(2573,2626),[41]⟩,
  ⟨(2575,2581),[20]⟩,
  ⟨(2594,2605),[13]⟩,
  ⟨(2752,2754),[45]⟩,
  ⟨(2753,2754),[51]⟩,
  ⟨(2849,2850),[23]⟩,
  ⟨(2869,2873),[39]⟩,
  ⟨(2891,2909),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1008
