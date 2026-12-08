module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R432
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 317), (279, 279), (310, 309), (295, 295), (300, 301), (326, 328), (305, 307), (359, 359), (265, 267), (296, 297), (329, 331), (328, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1191),[8]⟩,
  ⟨(1211,1213),[3]⟩,
  ⟨(1224,1228),[1]⟩,
  ⟨(1225,1230),[26]⟩,
  ⟨(1491,1495),[7]⟩,
  ⟨(1551,1554),[2]⟩,
  ⟨(1559,1562),[0]⟩,
  ⟨(1575,1578),[14]⟩,
  ⟨(1576,1577),[18]⟩,
  ⟨(1584,1591),[6]⟩,
  ⟨(1607,1613),[25]⟩,
  ⟨(1609,1614),[16]⟩,
  ⟨(1812,1817),[10]⟩,
  ⟨(1844,1849),[22]⟩,
  ⟨(1877,1883),[5]⟩,
  ⟨(1883,1887),[19]⟩,
  ⟨(2082,2090),[11]⟩,
  ⟨(2083,2089),[9]⟩,
  ⟨(2116,2126),[12]⟩,
  ⟨(2150,2157),[4]⟩,
  ⟨(2166,2170),[28]⟩,
  ⟨(2168,2171),[20]⟩,
  ⟨(2173,2179),[23]⟩,
  ⟨(2174,2178),[27]⟩,
  ⟨(2465,2472),[13]⟩,
  ⟨(2502,2506),[15]⟩,
  ⟨(2507,2513),[21]⟩,
  ⟨(2510,2519),[24]⟩,
  ⟨(2568,2574),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R432
