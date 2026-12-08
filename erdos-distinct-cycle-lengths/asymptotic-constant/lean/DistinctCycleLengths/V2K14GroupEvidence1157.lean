module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1157
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(221, 224), (307, 296), (295, 320), (295, 296), (291, 320), (295, 296), (295, 296), (295, 296), (295, 284), (300, 279), (292, 291), (293, 320), (269, 284), (271, 248), (258, 269)]
def word : Nat → Nat := fun i => (masks0_147[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1160),[6]⟩,
  ⟨(1135,1145),[41]⟩,
  ⟨(1151,1155),[17]⟩,
  ⟨(1152,1160),[1]⟩,
  ⟨(1166,1196),[3]⟩,
  ⟨(1406,1415),[26]⟩,
  ⟨(1412,1417),[9]⟩,
  ⟨(1664,1764),[10]⟩,
  ⟨(1680,1682),[8]⟩,
  ⟨(1703,1707),[43]⟩,
  ⟨(1708,1712),[31]⟩,
  ⟨(1779,1783),[14]⟩,
  ⟨(1900,1949),[5]⟩,
  ⟨(1923,1968),[16]⟩,
  ⟨(1928,1973),[4]⟩,
  ⟨(1937,1938),[2]⟩,
  ⟨(1951,1992),[15]⟩,
  ⟨(1961,1966),[0]⟩,
  ⟨(1966,2005),[40]⟩,
  ⟨(1967,1978),[44]⟩,
  ⟨(1968,1983),[28]⟩,
  ⟨(1971,1982),[30]⟩,
  ⟨(1973,2004),[25]⟩,
  ⟨(1988,2021),[13]⟩,
  ⟨(2011,2040),[23]⟩,
  ⟨(2014,2041),[47]⟩,
  ⟨(2018,2019),[38]⟩,
  ⟨(2022,2081),[7]⟩,
  ⟨(2038,2091),[37]⟩,
  ⟨(2055,2056),[36]⟩,
  ⟨(2061,2086),[46]⟩,
  ⟨(2076,2127),[34]⟩,
  ⟨(2223,2237),[48]⟩,
  ⟨(2234,2284),[12]⟩,
  ⟨(2274,2276),[33]⟩,
  ⟨(2277,2351),[20]⟩,
  ⟨(2336,2340),[27]⟩,
  ⟨(2499,2524),[19]⟩,
  ⟨(2527,2548),[18]⟩,
  ⟨(2529,2546),[45]⟩,
  ⟨(2534,2567),[42]⟩,
  ⟨(2539,2544),[32]⟩,
  ⟨(2583,2668),[24]⟩,
  ⟨(2598,2685),[11]⟩,
  ⟨(2617,2618),[50]⟩,
  ⟨(2621,2704),[21]⟩,
  ⟨(2637,2690),[49]⟩,
  ⟨(2789,2827),[51]⟩,
  ⟨(2796,2804),[39]⟩,
  ⟨(2838,2904),[35]⟩,
  ⟨(2847,2871),[22]⟩,
  ⟨(2902,2904),[29]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1157
