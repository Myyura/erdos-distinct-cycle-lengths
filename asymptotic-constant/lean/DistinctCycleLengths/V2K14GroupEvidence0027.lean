module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R27
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 312), (272, 264), (312, 316), (284, 288), (284, 288), (284, 288), (284, 288), (305, 288), (296, 304), (284, 288), (282, 280), (284, 288), (272, 272), (284, 288), (284, 288)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1145),[3]⟩,
  ⟨(1148,1168),[0]⟩,
  ⟨(1152,1156),[6]⟩,
  ⟨(1168,1169),[28]⟩,
  ⟨(1186,1196),[12]⟩,
  ⟨(1406,1416),[25]⟩,
  ⟨(1432,1440),[26]⟩,
  ⟨(1704,1728),[32]⟩,
  ⟨(1714,1720),[18]⟩,
  ⟨(1725,1728),[29]⟩,
  ⟨(1732,1748),[7]⟩,
  ⟨(1756,1763),[15]⟩,
  ⟨(1986,2008),[24, 46]⟩,
  ⟨(1988,2000),[5]⟩,
  ⟨(1990,1996),[17]⟩,
  ⟨(1992,1995),[49]⟩,
  ⟨(1996,2011),[42]⟩,
  ⟨(1998,2024),[47]⟩,
  ⟨(2000,2009),[30]⟩,
  ⟨(2000,2016),[4]⟩,
  ⟨(2002,2012),[16, 40]⟩,
  ⟨(2007,2008),[21, 50]⟩,
  ⟨(2012,2032),[27]⟩,
  ⟨(2016,2021),[2]⟩,
  ⟨(2028,2052),[11]⟩,
  ⟨(2032,2033),[1]⟩,
  ⟨(2040,2068),[34]⟩,
  ⟨(2052,2084),[35]⟩,
  ⟨(2061,2068),[9]⟩,
  ⟨(2260,2288),[33]⟩,
  ⟨(2280,2291),[22]⟩,
  ⟨(2294,2312),[19]⟩,
  ⟨(2308,2309),[36]⟩,
  ⟨(2322,2348),[44]⟩,
  ⟨(2582,2604),[41]⟩,
  ⟨(2587,2600),[20]⟩,
  ⟨(2588,2591),[14, 43]⟩,
  ⟨(2589,2592),[31]⟩,
  ⟨(2603,2604),[13]⟩,
  ⟨(2608,2644),[10]⟩,
  ⟨(2617,2628),[37]⟩,
  ⟨(2629,2644),[38]⟩,
  ⟨(2641,2660),[8]⟩,
  ⟨(2844,2868),[39]⟩,
  ⟨(2850,2872),[51]⟩,
  ⟨(2871,2872),[23, 48]⟩,
  ⟨(2878,2908),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R27
