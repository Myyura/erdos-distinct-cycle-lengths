module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1007
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 142), (340, 346), (340, 346), (352, 341), (352, 341), (269, 270), (269, 270), (269, 270), (269, 270), (284, 284), (284, 285), (269, 270), (269, 270), (282, 282), (284, 284)]
def word : Nat → Nat := fun i => (masks0_137[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(964,976),[0]⟩,
  ⟨(966,988),[26]⟩,
  ⟨(1104,1106),[2]⟩,
  ⟨(1104,1107),[25]⟩,
  ⟨(1106,1109),[38]⟩,
  ⟨(1500,1514),[1]⟩,
  ⟨(1507,1526),[14]⟩,
  ⟨(1639,1641),[3, 7]⟩,
  ⟨(1642,1646),[37]⟩,
  ⟨(1644,1649),[24]⟩,
  ⟨(1921,1923),[5, 9]⟩,
  ⟨(1923,1925),[4, 8, 27, 31]⟩,
  ⟨(1924,1925),[15, 19]⟩,
  ⟨(2040,2057),[23]⟩,
  ⟨(2044,2062),[13]⟩,
  ⟨(2182,2188),[36]⟩,
  ⟨(2205,2207),[6, 10, 29, 33]⟩,
  ⟨(2206,2207),[17, 21]⟩,
  ⟨(2207,2209),[28, 32]⟩,
  ⟨(2208,2209),[16, 20, 39, 43]⟩,
  ⟨(2489,2491),[30, 34]⟩,
  ⟨(2490,2491),[18, 22, 41, 45]⟩,
  ⟨(2492,2493),[40, 44]⟩,
  ⟨(2578,2596),[35]⟩,
  ⟨(2586,2602),[12]⟩,
  ⟨(2774,2775),[42, 46]⟩,
  ⟨(2994,2998),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1007
