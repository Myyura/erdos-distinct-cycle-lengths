module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1607
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 279), (293, 293), (284, 282), (275, 282), (277, 284), (278, 283), (270, 270), (280, 284), (273, 284), (283, 284), (281, 286), (272, 269), (279, 281), (295, 289), (280, 279)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1122),[2]⟩,
  ⟨(1122,1137),[42]⟩,
  ⟨(1124,1131),[0]⟩,
  ⟨(1125,1127),[27]⟩,
  ⟨(1138,1141),[28]⟩,
  ⟨(1377,1403),[7]⟩,
  ⟨(1404,1409),[3]⟩,
  ⟨(1655,1669),[26]⟩,
  ⟨(1687,1690),[41]⟩,
  ⟨(1688,1689),[1]⟩,
  ⟨(1692,1704),[29]⟩,
  ⟨(1697,1707),[14]⟩,
  ⟨(1939,1972),[47]⟩,
  ⟨(1942,1963),[32]⟩,
  ⟨(1942,1966),[18]⟩,
  ⟨(1949,1957),[10]⟩,
  ⟨(1954,1959),[8]⟩,
  ⟨(1955,1966),[9]⟩,
  ⟨(1959,1961),[31]⟩,
  ⟨(1959,1964),[17]⟩,
  ⟨(1960,1987),[33]⟩,
  ⟨(1960,1990),[19]⟩,
  ⟨(1961,1976),[22]⟩,
  ⟨(1964,1978),[21]⟩,
  ⟨(1965,1975),[36]⟩,
  ⟨(1967,1969),[4]⟩,
  ⟨(1968,1977),[35]⟩,
  ⟨(1970,1980),[43]⟩,
  ⟨(1971,1977),[37]⟩,
  ⟨(1972,1973),[23]⟩,
  ⟨(1982,1991),[6]⟩,
  ⟨(1985,1993),[5]⟩,
  ⟨(2215,2234),[40]⟩,
  ⟨(2226,2235),[25]⟩,
  ⟨(2248,2273),[15]⟩,
  ⟨(2250,2268),[30]⟩,
  ⟨(2260,2262),[12]⟩,
  ⟨(2511,2526),[50]⟩,
  ⟨(2516,2528),[48]⟩,
  ⟨(2524,2528),[49]⟩,
  ⟨(2531,2540),[38]⟩,
  ⟨(2532,2536),[24]⟩,
  ⟨(2533,2540),[44]⟩,
  ⟨(2537,2543),[34]⟩,
  ⟨(2537,2546),[20]⟩,
  ⟨(2548,2562),[46]⟩,
  ⟨(2551,2564),[45]⟩,
  ⟨(2786,2800),[39]⟩,
  ⟨(2787,2815),[51]⟩,
  ⟨(2790,2804),[11]⟩,
  ⟨(2806,2837),[16]⟩,
  ⟨(2813,2826),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1607
