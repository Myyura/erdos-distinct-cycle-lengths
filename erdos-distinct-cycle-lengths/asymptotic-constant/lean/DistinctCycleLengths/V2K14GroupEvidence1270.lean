module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1270
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 267), (289, 291), (265, 267), (289, 291), (304, 302), (307, 303), (265, 267), (266, 270), (297, 299), (289, 291), (289, 291), (304, 303), (295, 295), (265, 267), (265, 267)]
def word : Nat → Nat := fun i => (masks0_141[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1116),[1]⟩,
  ⟨(1123,1127),[14]⟩,
  ⟨(1127,1131),[30]⟩,
  ⟨(1146,1152),[18]⟩,
  ⟨(1153,1156),[40]⟩,
  ⟨(1421,1429),[0]⟩,
  ⟨(1430,1431),[7]⟩,
  ⟨(1691,1697),[3]⟩,
  ⟨(1701,1709),[16]⟩,
  ⟨(1702,1705),[13]⟩,
  ⟨(1705,1713),[28]⟩,
  ⟨(1709,1718),[48]⟩,
  ⟨(1910,1924),[4, 6]⟩,
  ⟨(1936,1952),[15, 17]⟩,
  ⟨(1943,1956),[35, 37]⟩,
  ⟨(1951,1963),[2]⟩,
  ⟨(1960,1965),[8]⟩,
  ⟨(1973,1983),[19]⟩,
  ⟨(1975,1981),[33]⟩,
  ⟨(2001,2009),[43]⟩,
  ⟨(2006,2015),[47]⟩,
  ⟨(2016,2020),[29, 31]⟩,
  ⟨(2023,2024),[21, 23]⟩,
  ⟨(2044,2051),[39]⟩,
  ⟨(2046,2049),[25]⟩,
  ⟨(2060,2061),[10, 12]⟩,
  ⟨(2254,2263),[36]⟩,
  ⟨(2258,2267),[24]⟩,
  ⟨(2269,2279),[5]⟩,
  ⟨(2280,2287),[11]⟩,
  ⟨(2298,2306),[42]⟩,
  ⟨(2503,2517),[20]⟩,
  ⟨(2505,2515),[34]⟩,
  ⟨(2531,2543),[44]⟩,
  ⟨(2536,2549),[49]⟩,
  ⟨(2559,2574),[50, 51]⟩,
  ⟨(2568,2574),[45, 46]⟩,
  ⟨(2574,2585),[41]⟩,
  ⟨(2576,2583),[27]⟩,
  ⟨(2803,2812),[9]⟩,
  ⟨(2832,2845),[38]⟩,
  ⟨(2836,2849),[22]⟩,
  ⟨(2866,2876),[32]⟩,
  ⟨(2873,2880),[26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1270
