module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1226
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(341, 342), (341, 342), (146, 147), (268, 269), (268, 269), (341, 342), (341, 342), (268, 245), (268, 269), (280, 305), (256, 257), (292, 293), (292, 293), (292, 293), (268, 269)]
def word : Nat → Nat := fun i => (masks0_162[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(962,989),[26]⟩,
  ⟨(974,977),[7]⟩,
  ⟨(1100,1120),[5]⟩,
  ⟨(1108,1112),[22]⟩,
  ⟨(1108,1136),[30]⟩,
  ⟨(1498,1503),[15]⟩,
  ⟨(1510,1515),[3]⟩,
  ⟨(1614,1632),[0]⟩,
  ⟨(1620,1626),[12]⟩,
  ⟨(1626,1644),[24]⟩,
  ⟨(1644,1650),[28]⟩,
  ⟨(1895,1912),[14]⟩,
  ⟨(1900,1931),[37]⟩,
  ⟨(1907,1924),[4, 8]⟩,
  ⟨(1912,1919),[16, 19, 27]⟩,
  ⟨(1924,1931),[2]⟩,
  ⟨(2017,2034),[17]⟩,
  ⟨(2029,2046),[1]⟩,
  ⟨(2168,2176),[43]⟩,
  ⟨(2188,2204),[18, 21]⟩,
  ⟨(2192,2200),[39]⟩,
  ⟨(2192,2224),[40, 42]⟩,
  ⟨(2200,2216),[10]⟩,
  ⟨(2204,2212),[23, 31, 33]⟩,
  ⟨(2204,2236),[29]⟩,
  ⟨(2216,2224),[6, 9]⟩,
  ⟨(2481,2496),[25]⟩,
  ⟨(2484,2493),[41, 44]⟩,
  ⟨(2484,2517),[45]⟩,
  ⟨(2496,2505),[35]⟩,
  ⟨(2496,2529),[32, 34]⟩,
  ⟨(2508,2517),[11]⟩,
  ⟨(2555,2570),[20]⟩,
  ⟨(2558,2567),[38]⟩,
  ⟨(2776,2786),[46]⟩,
  ⟨(2788,2822),[36]⟩,
  ⟨(2946,2960),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1226
