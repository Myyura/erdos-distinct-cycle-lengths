module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1147
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(339, 341), (270, 268), (291, 292), (159, 146), (291, 292), (243, 268), (339, 341), (339, 341), (269, 244), (267, 268), (339, 341), (279, 268), (303, 304), (281, 292), (267, 268)]
def word : Nat → Nat := fun i => (masks0_159[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(959,974),[1]⟩,
  ⟨(969,974),[14]⟩,
  ⟨(1106,1108),[3]⟩,
  ⟨(1119,1120),[23]⟩,
  ⟨(1130,1132),[13]⟩,
  ⟨(1506,1510),[35]⟩,
  ⟨(1522,1527),[11]⟩,
  ⟨(1608,1640),[36]⟩,
  ⟨(1629,1632),[6]⟩,
  ⟨(1630,1632),[9]⟩,
  ⟨(1643,1644),[26]⟩,
  ⟨(1900,1921),[37]⟩,
  ⟨(1900,1931),[24]⟩,
  ⟨(1900,1934),[0]⟩,
  ⟨(1910,1924),[8]⟩,
  ⟨(1912,1955),[45]⟩,
  ⟨(1917,1924),[41]⟩,
  ⟨(1920,1924),[19]⟩,
  ⟨(1920,1936),[4]⟩,
  ⟨(2022,2027),[7]⟩,
  ⟨(2030,2034),[38]⟩,
  ⟨(2167,2168),[32]⟩,
  ⟨(2192,2212),[25]⟩,
  ⟨(2192,2215),[2]⟩,
  ⟨(2192,2225),[15]⟩,
  ⟨(2198,2216),[43]⟩,
  ⟨(2201,2216),[20]⟩,
  ⟨(2201,2228),[5]⟩,
  ⟨(2204,2236),[46]⟩,
  ⟨(2204,2246),[33]⟩,
  ⟨(2204,2249),[10]⟩,
  ⟨(2208,2216),[29]⟩,
  ⟨(2208,2228),[39]⟩,
  ⟨(2211,2228),[17]⟩,
  ⟨(2484,2506),[16]⟩,
  ⟨(2489,2508),[31]⟩,
  ⟨(2489,2520),[40]⟩,
  ⟨(2492,2520),[18]⟩,
  ⟨(2496,2527),[34]⟩,
  ⟨(2496,2530),[12]⟩,
  ⟨(2496,2540),[21]⟩,
  ⟨(2499,2520),[27]⟩,
  ⟨(2554,2558),[44]⟩,
  ⟨(2558,2564),[30]⟩,
  ⟨(2780,2812),[28]⟩,
  ⟨(2788,2821),[22]⟩,
  ⟨(2948,2951),[42]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1147
