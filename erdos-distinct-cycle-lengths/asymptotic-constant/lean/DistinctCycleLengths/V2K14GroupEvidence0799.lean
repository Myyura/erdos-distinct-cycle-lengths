module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R799
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 312), (305, 304), (315, 314), (313, 312), (248, 248), (298, 298), (338, 338), (321, 320), (307, 306), (267, 267), (286, 285), (369, 368)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1149,1151),[1]⟩,
  ⟨(1183,1185),[3]⟩,
  ⟨(1231,1233),[26]⟩,
  ⟨(1234,1237),[8]⟩,
  ⟨(1463,1466),[16]⟩,
  ⟨(1525,1528),[18]⟩,
  ⟨(1546,1549),[14]⟩,
  ⟨(1556,1558),[6]⟩,
  ⟨(1577,1581),[25]⟩,
  ⟨(1580,1582),[0]⟩,
  ⟨(1582,1585),[7]⟩,
  ⟨(1609,1613),[2]⟩,
  ⟨(1724,1726),[5]⟩,
  ⟨(1853,1856),[19]⟩,
  ⟨(1880,1884),[22]⟩,
  ⟨(1887,1892),[10]⟩,
  ⟨(2050,2055),[20]⟩,
  ⟨(2054,2057),[12]⟩,
  ⟨(2107,2112),[9]⟩,
  ⟨(2135,2137),[4]⟩,
  ⟨(2135,2139),[27]⟩,
  ⟨(2137,2140),[11]⟩,
  ⟨(2156,2160),[23]⟩,
  ⟨(2164,2170),[28]⟩,
  ⟨(2421,2425),[24]⟩,
  ⟨(2462,2467),[13]⟩,
  ⟨(2502,2507),[15]⟩,
  ⟨(2506,2511),[21]⟩,
  ⟨(2547,2552),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R799
