module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1382
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(350, 346), (270, 267), (353, 356), (302, 299), (281, 284), (322, 318), (304, 305), (327, 326), (303, 301), (262, 258), (304, 304), (312, 313)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1190,1196),[26]⟩,
  ⟨(1197,1198),[8]⟩,
  ⟨(1199,1207),[3]⟩,
  ⟨(1201,1205),[1]⟩,
  ⟨(1498,1504),[6]⟩,
  ⟨(1531,1536),[16]⟩,
  ⟨(1543,1545),[2]⟩,
  ⟨(1556,1571),[14]⟩,
  ⟨(1562,1568),[25]⟩,
  ⟨(1585,1594),[18]⟩,
  ⟨(1600,1604),[0]⟩,
  ⟨(1607,1612),[7]⟩,
  ⟨(1785,1788),[19]⟩,
  ⟨(1830,1841),[10]⟩,
  ⟨(1866,1872),[5]⟩,
  ⟨(1873,1879),[22]⟩,
  ⟨(2069,2078),[12]⟩,
  ⟨(2091,2101),[4]⟩,
  ⟨(2094,2099),[20]⟩,
  ⟨(2094,2113),[11]⟩,
  ⟨(2116,2117),[9]⟩,
  ⟨(2125,2131),[28]⟩,
  ⟨(2155,2165),[23]⟩,
  ⟨(2184,2188),[27]⟩,
  ⟨(2418,2431),[21]⟩,
  ⟨(2468,2471),[15]⟩,
  ⟨(2495,2508),[13]⟩,
  ⟨(2540,2544),[24]⟩,
  ⟨(2567,2574),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1382
