module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R960
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 278), (294, 296), (302, 304), (303, 272), (294, 296), (270, 272), (262, 296), (327, 296), (294, 296), (270, 272), (301, 330), (270, 272), (300, 296), (270, 272), (270, 272)]
def word : Nat → Nat := fun i => (masks0_148[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1127,1194),[15]⟩,
  ⟨(1136,1144),[0]⟩,
  ⟨(1136,1194),[1]⟩,
  ⟨(1162,1166),[2]⟩,
  ⟨(1168,1170),[48]⟩,
  ⟨(1404,1408),[12]⟩,
  ⟨(1411,1422),[26]⟩,
  ⟨(1693,1704),[35]⟩,
  ⟨(1708,1714),[49]⟩,
  ⟨(1710,1718),[3]⟩,
  ⟨(1710,1768),[4]⟩,
  ⟨(1723,1794),[14]⟩,
  ⟨(1943,1958),[27]⟩,
  ⟨(1943,2010),[25]⟩,
  ⟨(1966,1982),[8]⟩,
  ⟨(1969,1976),[31, 33]⟩,
  ⟨(1973,2048),[20]⟩,
  ⟨(1974,1990),[9]⟩,
  ⟨(1982,2032),[6]⟩,
  ⟨(1990,2040),[7]⟩,
  ⟨(1999,2014),[28]⟩,
  ⟨(1999,2066),[24]⟩,
  ⟨(2000,2008),[13]⟩,
  ⟨(2000,2058),[10]⟩,
  ⟨(2006,2016),[40]⟩,
  ⟨(2014,2024),[41]⟩,
  ⟨(2025,2032),[30, 32]⟩,
  ⟨(2032,2034),[44, 46]⟩,
  ⟨(2039,2048),[18]⟩,
  ⟨(2233,2248),[37]⟩,
  ⟨(2262,2316),[5]⟩,
  ⟨(2282,2288),[50]⟩,
  ⟨(2289,2304),[34]⟩,
  ⟨(2297,2368),[16]⟩,
  ⟨(2505,2584),[21]⟩,
  ⟨(2531,2550),[29]⟩,
  ⟨(2571,2584),[19]⟩,
  ⟨(2594,2608),[42]⟩,
  ⟨(2597,2602),[23]⟩,
  ⟨(2600,2654),[11]⟩,
  ⟨(2602,2616),[43]⟩,
  ⟨(2628,2634),[45, 47]⟩,
  ⟨(2653,2658),[22]⟩,
  ⟨(2807,2822),[39]⟩,
  ⟨(2829,2848),[36]⟩,
  ⟨(2830,2840),[51]⟩,
  ⟨(2863,2878),[38]⟩,
  ⟨(2903,2912),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R960
