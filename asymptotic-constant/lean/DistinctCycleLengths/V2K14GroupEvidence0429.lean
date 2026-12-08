module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R429
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 318), (287, 286), (326, 323), (303, 302), (301, 302), (315, 319), (298, 301), (368, 367), (258, 261), (297, 298), (323, 326), (333, 333)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1195,1198),[8]⟩,
  ⟨(1221,1227),[26]⟩,
  ⟨(1225,1226),[3]⟩,
  ⟨(1228,1232),[1]⟩,
  ⟨(1502,1505),[7]⟩,
  ⟨(1566,1577),[6]⟩,
  ⟨(1567,1569),[2]⟩,
  ⟨(1575,1577),[0]⟩,
  ⟨(1590,1592),[14]⟩,
  ⟨(1597,1606),[25]⟩,
  ⟨(1608,1611),[18]⟩,
  ⟨(1610,1616),[16]⟩,
  ⟨(1821,1826),[10]⟩,
  ⟨(1852,1857),[22]⟩,
  ⟨(1879,1886),[5]⟩,
  ⟨(1900,1903),[19]⟩,
  ⟨(2075,2085),[11]⟩,
  ⟨(2095,2109),[12]⟩,
  ⟨(2096,2101),[9]⟩,
  ⟨(2148,2157),[4]⟩,
  ⟨(2179,2186),[23]⟩,
  ⟨(2192,2194),[28]⟩,
  ⟨(2200,2202),[27]⟩,
  ⟨(2204,2205),[20]⟩,
  ⟨(2472,2480),[13]⟩,
  ⟨(2506,2517),[24]⟩,
  ⟨(2526,2531),[21]⟩,
  ⟨(2531,2533),[15]⟩,
  ⟨(2583,2589),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R429
