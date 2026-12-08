module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R535
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 302), (286, 284), (289, 290), (277, 278), (348, 347), (277, 278), (269, 271), (286, 284), (277, 278), (286, 284), (277, 278), (264, 265), (293, 294), (277, 278), (325, 326)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1110),[6]⟩,
  ⟨(1124,1126),[28]⟩,
  ⟨(1148,1153),[0]⟩,
  ⟨(1203,1204),[3]⟩,
  ⟨(1215,1217),[12]⟩,
  ⟨(1426,1427),[26]⟩,
  ⟨(1436,1441),[25]⟩,
  ⟨(1718,1721),[7]⟩,
  ⟨(1720,1721),[29]⟩,
  ⟨(1723,1726),[15]⟩,
  ⟨(1745,1747),[18]⟩,
  ⟨(1758,1759),[32]⟩,
  ⟨(1934,1942),[24]⟩,
  ⟨(1952,1954),[49]⟩,
  ⟨(1963,1968),[34]⟩,
  ⟨(1976,1980),[16]⟩,
  ⟨(1981,1982),[1]⟩,
  ⟨(1992,1994),[42]⟩,
  ⟨(1998,2001),[46]⟩,
  ⟨(2008,2009),[50]⟩,
  ⟨(2016,2021),[17]⟩,
  ⟨(2019,2023),[9, 35]⟩,
  ⟨(2021,2023),[2, 27]⟩,
  ⟨(2039,2040),[40]⟩,
  ⟨(2054,2056),[21, 47]⟩,
  ⟨(2059,2061),[4]⟩,
  ⟨(2073,2077),[30]⟩,
  ⟨(2097,2102),[11]⟩,
  ⟨(2099,2102),[5]⟩,
  ⟨(2253,2256),[22]⟩,
  ⟨(2277,2282),[44]⟩,
  ⟨(2289,2290),[36]⟩,
  ⟨(2352,2356),[33]⟩,
  ⟨(2355,2358),[19]⟩,
  ⟨(2517,2524),[8]⟩,
  ⟨(2552,2557),[20]⟩,
  ⟨(2588,2589),[43]⟩,
  ⟨(2594,2595),[13]⟩,
  ⟨(2595,2603),[10]⟩,
  ⟨(2613,2615),[37]⟩,
  ⟨(2634,2636),[14, 41]⟩,
  ⟨(2669,2670),[38]⟩,
  ⟨(2670,2671),[31]⟩,
  ⟨(2807,2812),[51]⟩,
  ⟨(2863,2867),[23]⟩,
  ⟨(2871,2879),[45]⟩,
  ⟨(2922,2924),[39]⟩,
  ⟨(2926,2927),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R535
