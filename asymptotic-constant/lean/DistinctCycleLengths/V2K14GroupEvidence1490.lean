module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1490
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 312), (316, 313), (317, 313), (324, 319), (243, 241), (288, 291), (332, 336), (318, 317), (298, 295), (251, 254), (293, 289), (371, 366)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1155,1167),[1]⟩,
  ⟨(1171,1172),[3]⟩,
  ⟨(1199,1202),[26]⟩,
  ⟨(1221,1236),[8]⟩,
  ⟨(1457,1466),[16]⟩,
  ⟨(1515,1525),[18]⟩,
  ⟨(1535,1536),[6]⟩,
  ⟨(1552,1561),[14]⟩,
  ⟨(1558,1568),[25]⟩,
  ⟨(1568,1578),[0]⟩,
  ⟨(1575,1586),[7]⟩,
  ⟨(1617,1629),[2]⟩,
  ⟨(1700,1707),[5]⟩,
  ⟨(1833,1839),[19]⟩,
  ⟨(1865,1869),[22]⟩,
  ⟨(1894,1917),[10]⟩,
  ⟨(2025,2029),[12]⟩,
  ⟨(2046,2062),[20]⟩,
  ⟨(2098,2113),[27]⟩,
  ⟨(2106,2123),[9]⟩,
  ⟨(2113,2116),[4]⟩,
  ⟨(2120,2124),[11]⟩,
  ⟨(2135,2149),[23]⟩,
  ⟨(2147,2164),[28]⟩,
  ⟨(2394,2404),[24]⟩,
  ⟨(2439,2457),[13]⟩,
  ⟨(2496,2509),[15]⟩,
  ⟨(2506,2520),[21]⟩,
  ⟨(2543,2558),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1490
