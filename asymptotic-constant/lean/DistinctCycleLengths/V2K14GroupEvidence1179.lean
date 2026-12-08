module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1179
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(332, 305), (284, 309), (328, 354), (316, 313), (296, 298), (268, 265), (340, 339), (324, 275), (276, 279), (288, 338), (288, 287), (304, 308)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1266),[3]⟩,
  ⟨(1192,1198),[8]⟩,
  ⟨(1199,1200),[1]⟩,
  ⟨(1228,1231),[26]⟩,
  ⟨(1414,1460),[25]⟩,
  ⟨(1438,1492),[16]⟩,
  ⟨(1467,1524),[14]⟩,
  ⟨(1488,1537),[6]⟩,
  ⟨(1544,1597),[2]⟩,
  ⟨(1585,1588),[18]⟩,
  ⟨(1590,1592),[7]⟩,
  ⟨(1600,1604),[0]⟩,
  ⟨(1800,1801),[10]⟩,
  ⟨(1800,1847),[5]⟩,
  ⟨(1820,1821),[22]⟩,
  ⟨(1868,1871),[19]⟩,
  ⟨(2039,2084),[23]⟩,
  ⟨(2072,2119),[12]⟩,
  ⟨(2092,2150),[28]⟩,
  ⟨(2104,2148),[11]⟩,
  ⟨(2112,2162),[4]⟩,
  ⟨(2124,2174),[20]⟩,
  ⟨(2128,2179),[9]⟩,
  ⟨(2148,2157),[27]⟩,
  ⟨(2400,2449),[13]⟩,
  ⟨(2402,2452),[24]⟩,
  ⟨(2446,2500),[17]⟩,
  ⟨(2460,2461),[15]⟩,
  ⟨(2474,2476),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1179
