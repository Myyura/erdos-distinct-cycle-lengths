module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1123
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 275), (287, 277), (318, 313), (273, 277), (296, 301), (301, 302), (296, 301), (320, 313), (291, 296), (273, 277), (273, 277), (280, 284), (273, 253), (304, 309), (225, 229)]
def word : Nat → Nat := fun i => (masks0_122[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1113,1128),[0]⟩,
  ⟨(1122,1128),[29]⟩,
  ⟨(1144,1162),[3]⟩,
  ⟨(1164,1173),[6]⟩,
  ⟨(1169,1179),[12]⟩,
  ⟨(1399,1407),[26]⟩,
  ⟨(1419,1421),[24]⟩,
  ⟨(1644,1646),[33]⟩,
  ⟨(1690,1693),[13]⟩,
  ⟨(1707,1716),[18]⟩,
  ⟨(1715,1734),[9]⟩,
  ⟨(1785,1798),[28]⟩,
  ⟨(1911,1941),[47]⟩,
  ⟨(1920,1933),[27]⟩,
  ⟨(1923,1944),[41]⟩,
  ⟨(1929,1935),[50]⟩,
  ⟨(1945,1951),[5]⟩,
  ⟨(1952,1955),[25]⟩,
  ⟨(1966,1983),[11]⟩,
  ⟨(1975,1981),[2]⟩,
  ⟨(1992,2019),[46]⟩,
  ⟨(1997,2015),[30]⟩,
  ⟨(2004,2022),[40]⟩,
  ⟨(2007,2016),[49]⟩,
  ⟨(2013,2022),[4]⟩,
  ⟨(2018,2047),[36]⟩,
  ⟨(2023,2030),[34]⟩,
  ⟨(2024,2025),[16]⟩,
  ⟨(2034,2054),[10]⟩,
  ⟨(2037,2057),[20]⟩,
  ⟨(2046,2049),[1]⟩,
  ⟨(2049,2060),[14]⟩,
  ⟨(2216,2217),[39]⟩,
  ⟨(2218,2240),[19]⟩,
  ⟨(2258,2277),[22]⟩,
  ⟨(2307,2316),[32]⟩,
  ⟨(2362,2363),[42]⟩,
  ⟨(2523,2536),[31]⟩,
  ⟨(2534,2539),[44]⟩,
  ⟨(2544,2556),[35]⟩,
  ⟨(2544,2568),[37]⟩,
  ⟨(2556,2560),[17]⟩,
  ⟨(2568,2593),[21]⟩,
  ⟨(2580,2596),[15]⟩,
  ⟨(2599,2604),[8]⟩,
  ⟨(2612,2620),[43]⟩,
  ⟨(2670,2672),[7]⟩,
  ⟨(2759,2760),[51]⟩,
  ⟨(2782,2788),[23]⟩,
  ⟨(2879,2887),[38]⟩,
  ⟨(2881,2884),[45]⟩,
  ⟨(2890,2910),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1123
