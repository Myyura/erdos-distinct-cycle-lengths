module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R950
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(279, 280), (266, 266), (303, 303), (263, 263), (279, 280), (279, 280), (291, 292), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (287, 288)]
def word : Nat → Nat := fun i => (masks0_155[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1103,1106),[2]⟩,
  ⟨(1108,1111),[0]⟩,
  ⟨(1116,1120),[48]⟩,
  ⟨(1127,1129),[1]⟩,
  ⟨(1128,1132),[29]⟩,
  ⟨(1403,1408),[19]⟩,
  ⟨(1415,1418),[6]⟩,
  ⟨(1653,1657),[3]⟩,
  ⟨(1666,1671),[49]⟩,
  ⟨(1686,1692),[24]⟩,
  ⟨(1697,1701),[28]⟩,
  ⟨(1698,1703),[4]⟩,
  ⟨(1924,1929),[14, 32]⟩,
  ⟨(1936,1941),[8]⟩,
  ⟨(1937,1943),[18, 36]⟩,
  ⟨(1948,1954),[15]⟩,
  ⟨(1949,1955),[12]⟩,
  ⟨(1960,1964),[10]⟩,
  ⟨(1961,1966),[16, 34]⟩,
  ⟨(1961,1968),[37]⟩,
  ⟨(1972,1977),[21]⟩,
  ⟨(1973,1978),[40]⟩,
  ⟨(1973,1980),[13, 47]⟩,
  ⟨(1984,1989),[11, 45]⟩,
  ⟨(1985,1991),[17]⟩,
  ⟨(1997,2003),[7, 41]⟩,
  ⟨(2211,2217),[50]⟩,
  ⟨(2236,2243),[25]⟩,
  ⟨(2248,2254),[5]⟩,
  ⟨(2255,2261),[22]⟩,
  ⟨(2268,2275),[30]⟩,
  ⟨(2494,2501),[42]⟩,
  ⟨(2506,2512),[20, 38]⟩,
  ⟨(2506,2514),[33]⟩,
  ⟨(2507,2515),[46]⟩,
  ⟨(2518,2524),[44]⟩,
  ⟨(2518,2526),[9, 43]⟩,
  ⟨(2530,2537),[39]⟩,
  ⟨(2543,2551),[35]⟩,
  ⟨(2781,2789),[27]⟩,
  ⟨(2805,2812),[23]⟩,
  ⟨(2806,2814),[51]⟩,
  ⟨(2818,2826),[31]⟩,
  ⟨(2826,2835),[26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R950
