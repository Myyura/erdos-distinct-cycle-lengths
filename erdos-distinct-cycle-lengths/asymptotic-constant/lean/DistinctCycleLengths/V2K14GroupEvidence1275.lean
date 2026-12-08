module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1275
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 281), (267, 266), (292, 293), (263, 263), (280, 281), (280, 281), (280, 281), (280, 281), (292, 293), (280, 281), (292, 293), (280, 281), (280, 281), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_152[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1107,1109),[2]⟩,
  ⟨(1111,1114),[0]⟩,
  ⟨(1119,1121),[1]⟩,
  ⟨(1132,1136),[29, 48]⟩,
  ⟨(1407,1411),[14]⟩,
  ⟨(1420,1425),[11]⟩,
  ⟨(1658,1661),[3]⟩,
  ⟨(1683,1688),[49]⟩,
  ⟨(1691,1695),[28]⟩,
  ⟨(1692,1698),[4]⟩,
  ⟨(1704,1710),[24]⟩,
  ⟨(1942,1946),[6, 16]⟩,
  ⟨(1954,1958),[18, 40]⟩,
  ⟨(1955,1961),[10, 20, 32]⟩,
  ⟨(1967,1972),[7, 37]⟩,
  ⟨(1967,1973),[8, 44]⟩,
  ⟨(1968,1975),[39]⟩,
  ⟨(1979,1984),[13, 19]⟩,
  ⟨(1979,1985),[42]⟩,
  ⟨(1980,1987),[21, 33]⟩,
  ⟨(1992,1999),[9, 15, 45]⟩,
  ⟨(2230,2235),[50]⟩,
  ⟨(2243,2250),[5]⟩,
  ⟨(2255,2262),[25]⟩,
  ⟨(2263,2269),[22]⟩,
  ⟨(2264,2272),[30]⟩,
  ⟨(2490,2496),[34]⟩,
  ⟨(2502,2508),[36]⟩,
  ⟨(2503,2511),[38]⟩,
  ⟨(2514,2520),[12]⟩,
  ⟨(2515,2522),[35]⟩,
  ⟨(2526,2532),[46]⟩,
  ⟨(2527,2534),[17]⟩,
  ⟨(2539,2546),[41]⟩,
  ⟨(2551,2558),[47]⟩,
  ⟨(2564,2573),[43]⟩,
  ⟨(2802,2809),[27]⟩,
  ⟨(2814,2821),[23]⟩,
  ⟨(2815,2824),[31, 51]⟩,
  ⟨(2836,2846),[26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1275
