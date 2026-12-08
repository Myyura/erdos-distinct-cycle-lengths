module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1352
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(365, 364), (303, 302), (354, 356), (316, 316), (260, 258), (328, 326), (260, 258), (305, 306), (327, 327), (248, 250), (322, 322), (276, 276)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1141),[26]⟩,
  ⟨(1177,1179),[8]⟩,
  ⟨(1233,1234),[3]⟩,
  ⟨(1246,1250),[1]⟩,
  ⟨(1432,1434),[6]⟩,
  ⟨(1512,1515),[0]⟩,
  ⟨(1514,1515),[2]⟩,
  ⟨(1528,1531),[16]⟩,
  ⟨(1557,1558),[25]⟩,
  ⟨(1588,1592),[18]⟩,
  ⟨(1614,1617),[14]⟩,
  ⟨(1621,1622),[7]⟩,
  ⟨(1664,1665),[19]⟩,
  ⟨(1875,1877),[22]⟩,
  ⟨(1876,1877),[5]⟩,
  ⟨(1907,1909),[10]⟩,
  ⟨(2034,2040),[4]⟩,
  ⟨(2057,2061),[12]⟩,
  ⟨(2108,2110),[20]⟩,
  ⟨(2135,2137),[27]⟩,
  ⟨(2135,2139),[28]⟩,
  ⟨(2139,2142),[9]⟩,
  ⟨(2143,2147),[11]⟩,
  ⟨(2159,2164),[23]⟩,
  ⟨(2394,2395),[21]⟩,
  ⟨(2398,2402),[15]⟩,
  ⟨(2517,2521),[24]⟩,
  ⟨(2524,2526),[17]⟩,
  ⟨(2536,2537),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1352
