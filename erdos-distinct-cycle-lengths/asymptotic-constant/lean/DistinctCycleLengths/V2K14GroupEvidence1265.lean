module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1265
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 330), (276, 270), (290, 288), (305, 282), (289, 290), (281, 306), (245, 258), (327, 313), (299, 304), (257, 258), (315, 316), (267, 258), (279, 282), (281, 282), (281, 282)]
def word : Nat → Nat := fun i => (masks0_147[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1126,1146),[3]⟩,
  ⟨(1138,1160),[17]⟩,
  ⟨(1148,1161),[6]⟩,
  ⟨(1167,1202),[1]⟩,
  ⟨(1169,1180),[41]⟩,
  ⟨(1409,1432),[9]⟩,
  ⟨(1416,1426),[26]⟩,
  ⟨(1688,1697),[31]⟩,
  ⟨(1706,1742),[14]⟩,
  ⟨(1710,1728),[43]⟩,
  ⟨(1735,1754),[10]⟩,
  ⟨(1735,1785),[8]⟩,
  ⟨(1904,1929),[34]⟩,
  ⟨(1923,1934),[37]⟩,
  ⟨(1927,1943),[36]⟩,
  ⟨(1937,1957),[38]⟩,
  ⟨(1949,1984),[25]⟩,
  ⟨(1954,1955),[23]⟩,
  ⟨(1966,1973),[13]⟩,
  ⟨(1972,1986),[30]⟩,
  ⟨(2013,2014),[46]⟩,
  ⟨(2018,2019),[28]⟩,
  ⟨(2027,2037),[47]⟩,
  ⟨(2030,2046),[16]⟩,
  ⟨(2035,2049),[7]⟩,
  ⟨(2036,2064),[2]⟩,
  ⟨(2048,2058),[5]⟩,
  ⟨(2060,2074),[44]⟩,
  ⟨(2062,2066),[40]⟩,
  ⟨(2069,2092),[15]⟩,
  ⟨(2081,2110),[4]⟩,
  ⟨(2087,2098),[0]⟩,
  ⟨(2236,2238),[33]⟩,
  ⟨(2256,2279),[27]⟩,
  ⟨(2278,2311),[48]⟩,
  ⟨(2315,2350),[20]⟩,
  ⟨(2341,2359),[12]⟩,
  ⟨(2548,2577),[49]⟩,
  ⟨(2557,2595),[21]⟩,
  ⟨(2564,2589),[32]⟩,
  ⟨(2569,2613),[11]⟩,
  ⟨(2571,2591),[50]⟩,
  ⟨(2576,2616),[19]⟩,
  ⟨(2587,2589),[24]⟩,
  ⟨(2638,2639),[18]⟩,
  ⟨(2654,2669),[42]⟩,
  ⟨(2663,2666),[45]⟩,
  ⟨(2804,2820),[29]⟩,
  ⟨(2806,2819),[39]⟩,
  ⟨(2865,2887),[35]⟩,
  ⟨(2884,2885),[51]⟩,
  ⟨(2937,2939),[22]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1265
