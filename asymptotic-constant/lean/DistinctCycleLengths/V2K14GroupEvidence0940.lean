module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R940
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 277), (288, 286), (284, 285), (276, 275), (276, 277), (276, 277), (276, 277), (276, 277), (300, 301), (276, 277), (276, 277), (288, 289), (276, 277), (276, 277), (276, 277)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1114),[3]⟩,
  ⟨(1116,1117),[1]⟩,
  ⟨(1116,1120),[11, 48]⟩,
  ⟨(1128,1132),[16]⟩,
  ⟨(1400,1402),[0]⟩,
  ⟨(1404,1407),[26]⟩,
  ⟨(1656,1662),[45]⟩,
  ⟨(1676,1677),[5]⟩,
  ⟨(1676,1680),[7]⟩,
  ⟨(1692,1695),[14]⟩,
  ⟨(1692,1698),[36]⟩,
  ⟨(1932,1937),[6, 42]⟩,
  ⟨(1940,1947),[2]⟩,
  ⟨(1944,1946),[4, 40]⟩,
  ⟨(1944,1949),[10]⟩,
  ⟨(1952,1956),[44]⟩,
  ⟨(1956,1958),[8]⟩,
  ⟨(1956,1961),[19]⟩,
  ⟨(1964,1968),[12, 47]⟩,
  ⟨(1964,1971),[15, 29]⟩,
  ⟨(1968,1970),[27]⟩,
  ⟨(1968,1973),[22, 37]⟩,
  ⟨(1976,1980),[17, 31]⟩,
  ⟨(1976,1983),[33]⟩,
  ⟨(1988,1992),[35]⟩,
  ⟨(2216,2222),[41]⟩,
  ⟨(2232,2240),[32]⟩,
  ⟨(2240,2243),[9]⟩,
  ⟨(2252,2255),[18]⟩,
  ⟨(2256,2261),[34]⟩,
  ⟨(2492,2501),[46]⟩,
  ⟨(2496,2503),[51]⟩,
  ⟨(2504,2513),[13, 49]⟩,
  ⟨(2508,2512),[50]⟩,
  ⟨(2520,2524),[20]⟩,
  ⟨(2528,2537),[24]⟩,
  ⟨(2532,2536),[23, 39]⟩,
  ⟨(2540,2546),[25]⟩,
  ⟨(2780,2785),[43]⟩,
  ⟨(2792,2800),[28]⟩,
  ⟨(2796,2803),[30]⟩,
  ⟨(2816,2821),[21, 38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R940
