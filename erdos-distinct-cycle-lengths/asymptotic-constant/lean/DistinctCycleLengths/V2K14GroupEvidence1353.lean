module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1353
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(163, 164), (137, 144), (163, 164), (123, 124), (135, 136), (163, 164), (169, 170), (121, 122), (163, 158), (143, 144), (173, 162), (163, 176)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1188),[8]⟩,
  ⟨(1188,1192),[26]⟩,
  ⟨(1212,1216),[1]⟩,
  ⟨(1212,1232),[3]⟩,
  ⟨(1414,1436),[14]⟩,
  ⟨(1416,1430),[16]⟩,
  ⟨(1426,1436),[18]⟩,
  ⟨(1560,1562),[7]⟩,
  ⟨(1564,1566),[25]⟩,
  ⟨(1586,1620),[0]⟩,
  ⟨(1610,1632),[2]⟩,
  ⟨(1622,1632),[6]⟩,
  ⟨(1708,1744),[19]⟩,
  ⟨(1832,1844),[22]⟩,
  ⟨(1844,1856),[10]⟩,
  ⟨(1868,1880),[5]⟩,
  ⟨(1990,1992),[20]⟩,
  ⟨(2090,2128),[23]⟩,
  ⟨(2102,2128),[27]⟩,
  ⟨(2116,2126),[9]⟩,
  ⟨(2116,2138),[12]⟩,
  ⟨(2122,2136),[11]⟩,
  ⟨(2126,2140),[28]⟩,
  ⟨(2146,2196),[4]⟩,
  ⟨(2348,2400),[15]⟩,
  ⟨(2384,2412),[21]⟩,
  ⟨(2476,2492),[17]⟩,
  ⟨(2480,2500),[24]⟩,
  ⟨(2508,2512),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1353
