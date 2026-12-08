module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1019
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(325, 296), (280, 330), (292, 294), (275, 267), (280, 282), (321, 275), (256, 258), (280, 282), (316, 282), (260, 284), (284, 294), (268, 258), (256, 306), (315, 320), (272, 296)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1123,1178),[27]⟩,
  ⟨(1135,1145),[42]⟩,
  ⟨(1140,1177),[28]⟩,
  ⟨(1156,1159),[2]⟩,
  ⟨(1168,1169),[0]⟩,
  ⟨(1407,1419),[3]⟩,
  ⟨(1415,1417),[7]⟩,
  ⟨(1652,1694),[26]⟩,
  ⟨(1659,1753),[29]⟩,
  ⟨(1700,1725),[41]⟩,
  ⟨(1732,1784),[1]⟩,
  ⟨(1744,1765),[14]⟩,
  ⟨(1915,1937),[22]⟩,
  ⟨(1920,1932),[36]⟩,
  ⟨(1920,2000),[47]⟩,
  ⟨(1932,1997),[35]⟩,
  ⟨(1934,2011),[6]⟩,
  ⟨(1939,2074),[33]⟩,
  ⟨(1949,1980),[21]⟩,
  ⟨(1956,2074),[32]⟩,
  ⟨(1968,2035),[37]⟩,
  ⟨(1985,2018),[23]⟩,
  ⟨(1990,1992),[43]⟩,
  ⟨(1995,2002),[8]⟩,
  ⟨(1997,2062),[31]⟩,
  ⟨(1999,2023),[5]⟩,
  ⟨(2004,2077),[19]⟩,
  ⟨(2016,2023),[4]⟩,
  ⟨(2021,2077),[18]⟩,
  ⟨(2043,2105),[9]⟩,
  ⟨(2055,2064),[10]⟩,
  ⟨(2062,2065),[17]⟩,
  ⟨(2229,2241),[40]⟩,
  ⟨(2270,2277),[25]⟩,
  ⟨(2274,2317),[30]⟩,
  ⟨(2284,2320),[15]⟩,
  ⟨(2320,2334),[12]⟩,
  ⟨(2505,2580),[48]⟩,
  ⟨(2519,2582),[46]⟩,
  ⟨(2524,2654),[34]⟩,
  ⟨(2567,2640),[50]⟩,
  ⟨(2572,2644),[38]⟩,
  ⟨(2584,2594),[45]⟩,
  ⟨(2589,2627),[24]⟩,
  ⟨(2589,2657),[20]⟩,
  ⟨(2594,2601),[44]⟩,
  ⟨(2608,2628),[49]⟩,
  ⟨(2767,2855),[51]⟩,
  ⟨(2817,2854),[39]⟩,
  ⟨(2839,2910),[13]⟩,
  ⟨(2849,2850),[11]⟩,
  ⟨(2884,2899),[16]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1019
