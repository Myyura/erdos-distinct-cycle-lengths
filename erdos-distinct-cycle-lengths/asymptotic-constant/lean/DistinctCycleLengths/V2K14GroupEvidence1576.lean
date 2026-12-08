module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1576
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 300), (348, 343), (311, 307), (292, 294), (251, 250), (290, 285), (329, 326), (291, 291), (235, 243), (286, 282), (314, 311), (285, 284)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1144),[22]⟩,
  ⟨(1169,1181),[20]⟩,
  ⟨(1175,1181),[3]⟩,
  ⟨(1178,1184),[7]⟩,
  ⟨(1181,1186),[1]⟩,
  ⟨(1184,1185),[0]⟩,
  ⟨(1638,1639),[11]⟩,
  ⟨(1667,1669),[10]⟩,
  ⟨(1668,1673),[24]⟩,
  ⟨(1698,1702),[23]⟩,
  ⟨(1728,1739),[18]⟩,
  ⟨(1731,1739),[13]⟩,
  ⟨(1746,1749),[8]⟩,
  ⟨(1754,1761),[21]⟩,
  ⟨(1760,1773),[4]⟩,
  ⟨(1777,1785),[26]⟩,
  ⟨(1778,1786),[2]⟩,
  ⟨(1780,1790),[16]⟩,
  ⟨(1836,1854),[15]⟩,
  ⟨(1839,1846),[14]⟩,
  ⟨(1853,1873),[6]⟩,
  ⟨(1856,1865),[5]⟩,
  ⟨(2325,2339),[19]⟩,
  ⟨(2336,2343),[25]⟩,
  ⟨(2342,2348),[9]⟩,
  ⟨(2347,2348),[27]⟩,
  ⟨(2348,2353),[12]⟩,
  ⟨(2365,2382),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1576
