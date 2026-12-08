module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1095
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 285), (284, 291), (289, 286), (284, 281), (284, 281), (284, 291), (274, 271), (284, 281), (279, 286), (290, 285), (290, 275), (274, 281), (284, 281), (314, 285), (290, 285)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1142),[28]⟩,
  ⟨(1105,1137),[0]⟩,
  ⟨(1122,1162),[27]⟩,
  ⟨(1127,1157),[2]⟩,
  ⟨(1132,1148),[42]⟩,
  ⟨(1405,1420),[7]⟩,
  ⟨(1410,1415),[3]⟩,
  ⟨(1668,1704),[14]⟩,
  ⟨(1679,1691),[26]⟩,
  ⟨(1682,1694),[1]⟩,
  ⟨(1704,1730),[41]⟩,
  ⟨(1709,1721),[29]⟩,
  ⟨(1932,1985),[8]⟩,
  ⟨(1937,1960),[21]⟩,
  ⟨(1937,1980),[35]⟩,
  ⟨(1947,1990),[17, 31]⟩,
  ⟨(1952,1985),[4]⟩,
  ⟨(1955,1980),[22]⟩,
  ⟨(1961,2000),[9]⟩,
  ⟨(1965,2014),[6]⟩,
  ⟨(1970,1971),[5]⟩,
  ⟨(1970,1985),[47]⟩,
  ⟨(1970,2009),[23]⟩,
  ⟨(1975,1980),[36]⟩,
  ⟨(1980,1995),[43]⟩,
  ⟨(1980,2019),[19, 33]⟩,
  ⟨(1990,2009),[37]⟩,
  ⟨(1995,2000),[18, 32]⟩,
  ⟨(2005,2014),[10]⟩,
  ⟨(2216,2246),[25]⟩,
  ⟨(2250,2276),[12]⟩,
  ⟨(2259,2261),[40]⟩,
  ⟨(2266,2298),[30]⟩,
  ⟨(2271,2289),[15]⟩,
  ⟨(2512,2535),[48]⟩,
  ⟨(2532,2555),[44]⟩,
  ⟨(2535,2594),[46]⟩,
  ⟨(2540,2551),[45]⟩,
  ⟨(2541,2550),[49]⟩,
  ⟨(2545,2546),[20, 24, 34]⟩,
  ⟨(2546,2565),[38]⟩,
  ⟨(2555,2594),[50]⟩,
  ⟨(2779,2833),[11]⟩,
  ⟨(2784,2828),[39]⟩,
  ⟨(2818,2832),[51]⟩,
  ⟨(2828,2866),[16]⟩,
  ⟨(2843,2871),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1095
