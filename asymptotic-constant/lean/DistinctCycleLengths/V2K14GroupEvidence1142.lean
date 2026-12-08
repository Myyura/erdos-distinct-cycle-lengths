module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1142
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 339), (274, 272), (293, 272), (146, 147), (290, 291), (266, 267), (338, 339), (338, 339), (270, 269), (266, 267), (338, 339), (266, 267), (300, 295), (294, 293), (266, 267)]
def word : Nat → Nat := fun i => (masks0_159[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(950,969),[14]⟩,
  ⟨(970,971),[1]⟩,
  ⟨(1102,1123),[23]⟩,
  ⟨(1122,1126),[3, 13]⟩,
  ⟨(1506,1508),[35]⟩,
  ⟨(1507,1508),[11]⟩,
  ⟨(1624,1628),[36]⟩,
  ⟨(1628,1631),[6]⟩,
  ⟨(1642,1669),[26]⟩,
  ⟨(1652,1654),[9]⟩,
  ⟨(1900,1917),[24]⟩,
  ⟨(1903,1921),[19]⟩,
  ⟨(1910,1917),[41]⟩,
  ⟨(1918,1921),[37]⟩,
  ⟨(1922,1924),[0, 8]⟩,
  ⟨(1923,1924),[45]⟩,
  ⟨(1926,1928),[4]⟩,
  ⟨(2034,2039),[7]⟩,
  ⟨(2048,2052),[38]⟩,
  ⟨(2174,2195),[32]⟩,
  ⟨(2189,2203),[29]⟩,
  ⟨(2193,2211),[25]⟩,
  ⟨(2195,2217),[33]⟩,
  ⟨(2196,2215),[15, 20]⟩,
  ⟨(2198,2221),[17]⟩,
  ⟨(2204,2210),[43]⟩,
  ⟨(2210,2212),[39]⟩,
  ⟨(2216,2217),[2]⟩,
  ⟨(2216,2218),[46]⟩,
  ⟨(2219,2222),[5, 10]⟩,
  ⟨(2482,2497),[31]⟩,
  ⟨(2484,2503),[27]⟩,
  ⟨(2488,2511),[34]⟩,
  ⟨(2489,2509),[16]⟩,
  ⟨(2491,2515),[18, 21]⟩,
  ⟨(2504,2505),[40]⟩,
  ⟨(2512,2516),[12]⟩,
  ⟨(2559,2577),[30]⟩,
  ⟨(2578,2580),[44]⟩,
  ⟨(2777,2797),[28]⟩,
  ⟨(2784,2809),[22]⟩,
  ⟨(2960,2965),[42]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1142
