module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1528
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 259), (300, 316), (306, 289), (284, 298), (279, 291), (292, 289), (263, 270), (290, 294), (260, 255), (281, 282), (325, 325), (287, 293), (277, 277), (299, 287), (253, 249)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1117,1134),[11]⟩,
  ⟨(1118,1123),[3]⟩,
  ⟨(1129,1153),[1]⟩,
  ⟨(1146,1149),[48]⟩,
  ⟨(1156,1176),[16]⟩,
  ⟨(1394,1420),[26]⟩,
  ⟨(1413,1414),[0]⟩,
  ⟨(1655,1672),[36]⟩,
  ⟨(1681,1703),[7]⟩,
  ⟨(1689,1697),[45]⟩,
  ⟨(1707,1735),[14]⟩,
  ⟨(1745,1758),[5]⟩,
  ⟨(1920,1958),[4]⟩,
  ⟨(1927,1939),[33]⟩,
  ⟨(1931,1966),[37]⟩,
  ⟨(1934,1943),[2]⟩,
  ⟨(1937,1938),[15]⟩,
  ⟨(1941,1965),[19]⟩,
  ⟨(1944,1947),[29]⟩,
  ⟨(1947,1961),[6]⟩,
  ⟨(1957,1998),[8]⟩,
  ⟨(1965,1991),[27]⟩,
  ⟨(1978,2005),[22]⟩,
  ⟨(1984,2001),[10]⟩,
  ⟨(1991,2006),[17]⟩,
  ⟨(1992,1996),[35]⟩,
  ⟨(2000,2013),[31]⟩,
  ⟨(2005,2007),[12]⟩,
  ⟨(2023,2063),[40]⟩,
  ⟨(2050,2066),[42]⟩,
  ⟨(2054,2064),[47]⟩,
  ⟨(2071,2072),[44]⟩,
  ⟨(2203,2215),[32]⟩,
  ⟨(2203,2234),[34]⟩,
  ⟨(2253,2266),[41]⟩,
  ⟨(2308,2338),[9]⟩,
  ⟨(2323,2340),[18]⟩,
  ⟨(2502,2537),[39]⟩,
  ⟨(2512,2536),[20]⟩,
  ⟨(2528,2532),[24]⟩,
  ⟨(2528,2534),[13]⟩,
  ⟨(2549,2576),[23]⟩,
  ⟨(2560,2609),[50]⟩,
  ⟨(2583,2585),[49]⟩,
  ⟨(2585,2597),[25]⟩,
  ⟨(2587,2612),[51]⟩,
  ⟨(2593,2600),[46]⟩,
  ⟨(2746,2782),[30]⟩,
  ⟨(2772,2779),[28]⟩,
  ⟨(2819,2839),[38]⟩,
  ⟨(2880,2901),[43]⟩,
  ⟨(2886,2920),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1528
