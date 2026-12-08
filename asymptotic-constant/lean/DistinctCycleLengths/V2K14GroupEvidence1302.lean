module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1302
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 281), (292, 291), (293, 293), (280, 279), (280, 281), (292, 293), (280, 281), (280, 281), (280, 281), (280, 281), (293, 293), (280, 281), (280, 281), (280, 281), (289, 289)]
def word : Nat → Nat := fun i => (masks0_149[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1129,1130),[0]⟩,
  ⟨(1132,1134),[3]⟩,
  ⟨(1133,1136),[23, 42]⟩,
  ⟨(1157,1158),[28]⟩,
  ⟨(1413,1415),[1]⟩,
  ⟨(1421,1425),[12]⟩,
  ⟨(1680,1686),[37]⟩,
  ⟨(1701,1702),[4]⟩,
  ⟨(1702,1704),[24]⟩,
  ⟨(1705,1710),[31]⟩,
  ⟨(1730,1732),[14]⟩,
  ⟨(1972,1977),[11, 33]⟩,
  ⟨(1973,1977),[35]⟩,
  ⟨(1981,1987),[34]⟩,
  ⟨(1982,1987),[2, 36]⟩,
  ⟨(1984,1987),[7, 29]⟩,
  ⟨(1985,1987),[5]⟩,
  ⟨(1985,1989),[19]⟩,
  ⟨(1986,1989),[21, 43]⟩,
  ⟨(1993,1997),[8]⟩,
  ⟨(1994,1997),[6, 40]⟩,
  ⟨(1994,1999),[20, 50]⟩,
  ⟨(1995,1999),[22]⟩,
  ⟨(1997,1999),[15]⟩,
  ⟨(2007,2009),[26]⟩,
  ⟨(2249,2254),[38]⟩,
  ⟨(2274,2276),[27]⟩,
  ⟨(2274,2278),[32]⟩,
  ⟨(2277,2282),[9]⟩,
  ⟨(2278,2284),[17]⟩,
  ⟨(2545,2549),[39]⟩,
  ⟨(2545,2551),[49]⟩,
  ⟨(2553,2559),[30]⟩,
  ⟨(2555,2561),[44]⟩,
  ⟨(2557,2561),[47]⟩,
  ⟨(2558,2561),[25, 45]⟩,
  ⟨(2566,2571),[16, 48]⟩,
  ⟨(2567,2571),[46]⟩,
  ⟨(2821,2826),[41]⟩,
  ⟨(2825,2834),[13]⟩,
  ⟨(2846,2850),[10]⟩,
  ⟨(2847,2852),[18, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1302
