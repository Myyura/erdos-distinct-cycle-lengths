module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1219
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 271), (265, 269), (290, 294), (265, 269), (290, 294), (342, 323), (290, 294), (290, 294), (295, 276), (289, 269), (330, 311), (265, 269), (265, 269), (273, 302), (265, 293)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1126),[3, 6]⟩,
  ⟨(1141,1147),[28]⟩,
  ⟨(1170,1177),[12]⟩,
  ⟨(1186,1192),[0]⟩,
  ⟨(1398,1444),[25]⟩,
  ⟨(1401,1428),[26]⟩,
  ⟨(1677,1679),[32]⟩,
  ⟨(1707,1708),[15, 18]⟩,
  ⟨(1722,1724),[7]⟩,
  ⟨(1749,1775),[29]⟩,
  ⟨(1915,1992),[2, 5, 9, 11]⟩,
  ⟨(1936,1941),[27, 35]⟩,
  ⟨(1978,2032),[17, 21]⟩,
  ⟨(1981,1999),[47, 50]⟩,
  ⟨(1989,2008),[30, 34]⟩,
  ⟨(1997,2004),[1, 4]⟩,
  ⟨(2029,2071),[40, 42, 46, 49]⟩,
  ⟨(2044,2060),[16, 24]⟩,
  ⟨(2237,2246),[22]⟩,
  ⟨(2261,2274),[44]⟩,
  ⟨(2279,2313),[33, 36]⟩,
  ⟨(2306,2319),[19]⟩,
  ⟨(2516,2529),[31, 38]⟩,
  ⟨(2558,2620),[14]⟩,
  ⟨(2569,2579),[41, 43]⟩,
  ⟨(2577,2588),[37]⟩,
  ⟨(2577,2592),[8, 10]⟩,
  ⟨(2632,2640),[13, 20]⟩,
  ⟨(2799,2804),[51]⟩,
  ⟨(2809,2851),[39]⟩,
  ⟨(2844,2849),[23]⟩,
  ⟨(2876,2895),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1219
