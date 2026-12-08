module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R426
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 340), (240, 240), (269, 272), (338, 336), (267, 264), (372, 368), (250, 248), (329, 328), (246, 248), (334, 332), (308, 312), (347, 344)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1156,1159),[1, 26]⟩,
  ⟨(1192,1198),[8]⟩,
  ⟨(1212,1215),[3]⟩,
  ⟨(1414,1416),[2]⟩,
  ⟨(1444,1447),[7]⟩,
  ⟨(1468,1477),[0]⟩,
  ⟨(1600,1602),[25]⟩,
  ⟨(1604,1611),[6]⟩,
  ⟨(1608,1614),[16, 18]⟩,
  ⟨(1612,1623),[14]⟩,
  ⟨(1704,1706),[22]⟩,
  ⟨(1820,1823),[10]⟩,
  ⟨(1852,1865),[19]⟩,
  ⟨(1888,1894),[5]⟩,
  ⟨(1918,1920),[9]⟩,
  ⟨(2073,2076),[28]⟩,
  ⟨(2084,2085),[20]⟩,
  ⟨(2108,2115),[12]⟩,
  ⟨(2112,2124),[11]⟩,
  ⟨(2128,2136),[27]⟩,
  ⟨(2132,2145),[23]⟩,
  ⟨(2136,2154),[4]⟩,
  ⟨(2380,2385),[24]⟩,
  ⟨(2400,2412),[15]⟩,
  ⟨(2480,2490),[21]⟩,
  ⟨(2548,2557),[17]⟩,
  ⟨(2552,2558),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R426
