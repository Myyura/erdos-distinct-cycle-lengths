module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1543
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 280), (330, 330), (327, 332), (328, 330), (331, 331), (331, 329), (330, 331), (290, 284), (332, 331), (287, 279), (330, 331), (290, 282)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1223,1237),[6]⟩,
  ⟨(1223,1240),[26]⟩,
  ⟨(1224,1237),[15]⟩,
  ⟨(1225,1237),[0]⟩,
  ⟨(1601,1605),[3]⟩,
  ⟨(1601,1611),[1]⟩,
  ⟨(1602,1608),[13]⟩,
  ⟨(1604,1606),[7]⟩,
  ⟨(1604,1608),[2]⟩,
  ⟨(1605,1610),[17]⟩,
  ⟨(1605,1611),[8]⟩,
  ⟨(1608,1609),[22]⟩,
  ⟨(1879,1897),[11]⟩,
  ⟨(1884,1894),[5]⟩,
  ⟨(1888,1903),[25]⟩,
  ⟨(1889,1896),[16]⟩,
  ⟨(2162,2188),[4]⟩,
  ⟨(2165,2182),[19]⟩,
  ⟨(2165,2183),[14]⟩,
  ⟨(2166,2187),[20]⟩,
  ⟨(2166,2189),[27]⟩,
  ⟨(2168,2185),[18]⟩,
  ⟨(2169,2186),[28]⟩,
  ⟨(2169,2192),[23]⟩,
  ⟨(2544,2556),[12]⟩,
  ⟨(2544,2560),[10]⟩,
  ⟨(2548,2553),[21]⟩,
  ⟨(2549,2560),[24]⟩,
  ⟨(2639,2645),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1543
