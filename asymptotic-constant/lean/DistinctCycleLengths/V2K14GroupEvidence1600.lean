module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1600
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 315), (305, 311), (304, 304), (352, 348), (271, 263), (338, 334), (263, 266), (320, 319), (289, 289), (309, 313), (327, 326), (286, 274)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1198),[8]⟩,
  ⟨(1181,1187),[26]⟩,
  ⟨(1212,1215),[1]⟩,
  ⟨(1256,1262),[3]⟩,
  ⟨(1422,1433),[0]⟩,
  ⟨(1481,1485),[2]⟩,
  ⟨(1513,1523),[6]⟩,
  ⟨(1517,1522),[7]⟩,
  ⟨(1542,1560),[25]⟩,
  ⟨(1590,1608),[16]⟩,
  ⟨(1594,1599),[18]⟩,
  ⟨(1624,1627),[14]⟩,
  ⟨(1783,1801),[19]⟩,
  ⟨(1819,1823),[22]⟩,
  ⟨(1855,1858),[5]⟩,
  ⟨(1863,1868),[10]⟩,
  ⟨(2076,2081),[4]⟩,
  ⟨(2077,2088),[27]⟩,
  ⟨(2105,2118),[23]⟩,
  ⟨(2107,2111),[9]⟩,
  ⟨(2136,2140),[28]⟩,
  ⟨(2139,2149),[12]⟩,
  ⟨(2165,2176),[11]⟩,
  ⟨(2184,2188),[20]⟩,
  ⟨(2416,2421),[24]⟩,
  ⟨(2419,2439),[15]⟩,
  ⟨(2471,2472),[21]⟩,
  ⟨(2486,2499),[17]⟩,
  ⟨(2503,2514),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1600
