module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R459
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 280), (296, 297), (284, 284), (264, 264), (320, 321), (325, 325), (312, 313), (304, 305), (312, 313), (304, 305), (329, 329), (345, 345)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1209,1211),[3]⟩,
  ⟨(1225,1227),[1]⟩,
  ⟨(1232,1236),[26]⟩,
  ⟨(1241,1243),[8]⟩,
  ⟨(1436,1438),[18]⟩,
  ⟨(1452,1454),[7]⟩,
  ⟨(1469,1471),[14]⟩,
  ⟨(1541,1543),[0]⟩,
  ⟨(1542,1544),[16]⟩,
  ⟨(1566,1568),[2]⟩,
  ⟨(1615,1617),[6, 25]⟩,
  ⟨(1826,1828),[10]⟩,
  ⟨(1833,1837),[22]⟩,
  ⟨(1842,1844),[5]⟩,
  ⟨(1849,1853),[19]⟩,
  ⟨(2093,2097),[11]⟩,
  ⟨(2101,2105),[20]⟩,
  ⟨(2117,2121),[9]⟩,
  ⟨(2149,2153),[27]⟩,
  ⟨(2166,2170),[12]⟩,
  ⟨(2174,2178),[28]⟩,
  ⟨(2182,2186),[4, 23]⟩,
  ⟨(2434,2438),[21]⟩,
  ⟨(2443,2445),[13, 17]⟩,
  ⟨(2450,2454),[15]⟩,
  ⟨(2466,2470),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R459
