module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R74
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(353, 350), (281, 282), (322, 324), (321, 318), (250, 252), (253, 250), (319, 318), (271, 270), (275, 278), (354, 356), (319, 318), (356, 360)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1202,1203),[1]⟩,
  ⟨(1202,1208),[8]⟩,
  ⟨(1210,1212),[3]⟩,
  ⟨(1219,1222),[26]⟩,
  ⟨(1408,1414),[16]⟩,
  ⟨(1470,1479),[14]⟩,
  ⟨(1474,1476),[25]⟩,
  ⟨(1588,1590),[7]⟩,
  ⟨(1597,1602),[2]⟩,
  ⟨(1600,1604),[0]⟩,
  ⟨(1601,1602),[6]⟩,
  ⟨(1618,1621),[18]⟩,
  ⟨(1721,1722),[22]⟩,
  ⟨(1850,1851),[5]⟩,
  ⟨(1871,1874),[19]⟩,
  ⟨(1905,1906),[10]⟩,
  ⟨(2039,2042),[23]⟩,
  ⟨(2087,2090),[9]⟩,
  ⟨(2090,2091),[12]⟩,
  ⟨(2118,2120),[20]⟩,
  ⟨(2152,2156),[11]⟩,
  ⟨(2166,2168),[4]⟩,
  ⟨(2178,2188),[28]⟩,
  ⟨(2181,2190),[27]⟩,
  ⟨(2360,2362),[24]⟩,
  ⟨(2373,2374),[15]⟩,
  ⟨(2508,2514),[17]⟩,
  ⟨(2553,2554),[13]⟩,
  ⟨(2572,2574),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R74
