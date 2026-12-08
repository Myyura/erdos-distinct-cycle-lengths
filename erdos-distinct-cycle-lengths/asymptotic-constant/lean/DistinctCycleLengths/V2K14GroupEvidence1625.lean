module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1625
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 300), (254, 252), (349, 350), (311, 319), (310, 293), (279, 273), (351, 352), (282, 279), (243, 242), (317, 322), (317, 319), (328, 333)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1164,1175),[1]⟩,
  ⟨(1187,1192),[8]⟩,
  ⟨(1193,1195),[26]⟩,
  ⟨(1197,1199),[3]⟩,
  ⟨(1420,1423),[14]⟩,
  ⟨(1446,1449),[25]⟩,
  ⟨(1483,1499),[16]⟩,
  ⟨(1548,1563),[7]⟩,
  ⟨(1553,1570),[18]⟩,
  ⟨(1592,1599),[6]⟩,
  ⟨(1599,1606),[2]⟩,
  ⟨(1628,1632),[0]⟩,
  ⟨(1747,1765),[10]⟩,
  ⟨(1748,1758),[22]⟩,
  ⟨(1857,1866),[5]⟩,
  ⟨(1898,1899),[19]⟩,
  ⟨(1972,1990),[23]⟩,
  ⟨(2049,2060),[11]⟩,
  ⟨(2090,2097),[28]⟩,
  ⟨(2119,2123),[27]⟩,
  ⟨(2120,2128),[12]⟩,
  ⟨(2125,2133),[4]⟩,
  ⟨(2127,2135),[9]⟩,
  ⟨(2134,2140),[20]⟩,
  ⟨(2408,2425),[24]⟩,
  ⟨(2438,2458),[13]⟩,
  ⟨(2451,2464),[15]⟩,
  ⟨(2454,2476),[21]⟩,
  ⟨(2511,2525),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1625
