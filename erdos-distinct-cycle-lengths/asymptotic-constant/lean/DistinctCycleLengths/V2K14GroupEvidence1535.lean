module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1535
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(340, 340), (266, 264), (292, 291), (148, 145), (288, 296), (268, 267), (338, 338), (337, 346), (268, 267), (267, 266), (339, 337), (265, 267), (290, 292), (291, 293), (268, 269)]
def word : Nat → Nat := fun i => (masks0_160[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(966,977),[1]⟩,
  ⟨(968,971),[14]⟩,
  ⟨(1113,1117),[23]⟩,
  ⟨(1114,1121),[13]⟩,
  ⟨(1114,1122),[3]⟩,
  ⟨(1498,1512),[11]⟩,
  ⟨(1500,1503),[35]⟩,
  ⟨(1621,1625),[6]⟩,
  ⟨(1627,1630),[36]⟩,
  ⟨(1647,1651),[26]⟩,
  ⟨(1648,1659),[9]⟩,
  ⟨(1909,1916),[19]⟩,
  ⟨(1912,1915),[45]⟩,
  ⟨(1913,1916),[41]⟩,
  ⟨(1915,1919),[37]⟩,
  ⟨(1915,1922),[8]⟩,
  ⟨(1915,1927),[0]⟩,
  ⟨(1917,1923),[4]⟩,
  ⟨(1920,1924),[24]⟩,
  ⟨(2032,2050),[7]⟩,
  ⟨(2033,2038),[38]⟩,
  ⟨(2184,2185),[32]⟩,
  ⟨(2203,2209),[10]⟩,
  ⟨(2203,2217),[43]⟩,
  ⟨(2205,2213),[46]⟩,
  ⟨(2205,2218),[39]⟩,
  ⟨(2206,2208),[33]⟩,
  ⟨(2206,2210),[20, 29]⟩,
  ⟨(2206,2215),[15]⟩,
  ⟨(2207,2212),[2]⟩,
  ⟨(2208,2209),[5]⟩,
  ⟨(2208,2211),[17]⟩,
  ⟨(2209,2212),[25]⟩,
  ⟨(2493,2510),[12]⟩,
  ⟨(2494,2497),[21]⟩,
  ⟨(2496,2500),[18]⟩,
  ⟨(2496,2511),[31]⟩,
  ⟨(2497,2503),[40]⟩,
  ⟨(2498,2500),[16]⟩,
  ⟨(2498,2507),[34]⟩,
  ⟨(2498,2512),[27]⟩,
  ⟨(2569,2575),[30]⟩,
  ⟨(2570,2572),[44]⟩,
  ⟨(2784,2798),[22]⟩,
  ⟨(2790,2797),[28]⟩,
  ⟨(2956,2961),[42]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1535
