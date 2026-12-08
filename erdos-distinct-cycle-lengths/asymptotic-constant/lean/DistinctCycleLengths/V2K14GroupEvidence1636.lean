module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1636
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 290), (325, 328), (328, 331), (323, 326), (325, 326), (325, 327), (327, 329), (293, 292), (302, 297), (287, 287), (326, 328), (290, 291)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1203,1207),[26]⟩,
  ⟨(1230,1235),[6]⟩,
  ⟨(1230,1236),[15]⟩,
  ⟨(1232,1238),[0]⟩,
  ⟨(1563,1564),[13]⟩,
  ⟨(1567,1569),[8]⟩,
  ⟨(1569,1573),[7]⟩,
  ⟨(1575,1577),[22]⟩,
  ⟨(1590,1599),[1]⟩,
  ⟨(1592,1599),[17]⟩,
  ⟨(1592,1602),[3]⟩,
  ⟨(1594,1605),[2]⟩,
  ⟨(1851,1855),[11]⟩,
  ⟨(1863,1864),[25]⟩,
  ⟨(1882,1891),[5]⟩,
  ⟨(1884,1894),[16]⟩,
  ⟨(2145,2150),[14]⟩,
  ⟨(2147,2148),[27]⟩,
  ⟨(2151,2153),[23]⟩,
  ⟨(2151,2154),[28]⟩,
  ⟨(2168,2178),[4]⟩,
  ⟨(2170,2178),[20]⟩,
  ⟨(2172,2182),[19]⟩,
  ⟨(2174,2185),[18]⟩,
  ⟨(2505,2513),[12]⟩,
  ⟨(2507,2516),[10]⟩,
  ⟨(2515,2520),[24]⟩,
  ⟨(2534,2547),[21]⟩,
  ⟨(2581,2592),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1636
