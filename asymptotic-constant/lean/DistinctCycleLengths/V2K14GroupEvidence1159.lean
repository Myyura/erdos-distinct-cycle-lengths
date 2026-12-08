module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1159
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(223, 224), (307, 296), (295, 320), (307, 284), (301, 300), (295, 296), (295, 296), (295, 296), (295, 284), (295, 284), (287, 288), (295, 320), (271, 284), (271, 248), (263, 264)]
def word : Nat → Nat := fun i => (masks0_147[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1126,1140),[6]⟩,
  ⟨(1128,1174),[1]⟩,
  ⟨(1132,1140),[41]⟩,
  ⟨(1148,1152),[17]⟩,
  ⟨(1168,1196),[3]⟩,
  ⟨(1408,1415),[26]⟩,
  ⟨(1412,1419),[9]⟩,
  ⟨(1668,1698),[8]⟩,
  ⟨(1668,1724),[43]⟩,
  ⟨(1680,1744),[10]⟩,
  ⟨(1708,1714),[31]⟩,
  ⟨(1774,1780),[14]⟩,
  ⟨(1912,1955),[2]⟩,
  ⟨(1919,1924),[5]⟩,
  ⟨(1935,1940),[16]⟩,
  ⟨(1944,1985),[0]⟩,
  ⟨(1949,1956),[4]⟩,
  ⟨(1956,2009),[40]⟩,
  ⟨(1964,1993),[30]⟩,
  ⟨(1965,1972),[15]⟩,
  ⟨(1968,1973),[44]⟩,
  ⟨(1968,1975),[28]⟩,
  ⟨(1977,1996),[25]⟩,
  ⟨(1997,2016),[13]⟩,
  ⟨(2013,2032),[23]⟩,
  ⟨(2016,2033),[47]⟩,
  ⟨(2017,2024),[38]⟩,
  ⟨(2044,2051),[7]⟩,
  ⟨(2053,2060),[36]⟩,
  ⟨(2056,2075),[46]⟩,
  ⟨(2059,2064),[37]⟩,
  ⟨(2095,2100),[34]⟩,
  ⟨(2208,2248),[48]⟩,
  ⟨(2244,2298),[33]⟩,
  ⟨(2252,2272),[12]⟩,
  ⟨(2286,2328),[20]⟩,
  ⟨(2336,2340),[27]⟩,
  ⟨(2496,2513),[19]⟩,
  ⟨(2516,2569),[42]⟩,
  ⟨(2524,2553),[32]⟩,
  ⟨(2528,2533),[45]⟩,
  ⟨(2528,2543),[18]⟩,
  ⟨(2609,2628),[24]⟩,
  ⟨(2611,2620),[50]⟩,
  ⟨(2629,2648),[11]⟩,
  ⟨(2645,2664),[21]⟩,
  ⟨(2653,2660),[49]⟩,
  ⟨(2784,2822),[39]⟩,
  ⟨(2802,2812),[51]⟩,
  ⟨(2852,2884),[35]⟩,
  ⟨(2856,2858),[22]⟩,
  ⟨(2872,2924),[29]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1159
