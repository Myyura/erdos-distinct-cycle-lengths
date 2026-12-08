module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1461
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 273), (285, 249), (335, 325), (333, 289), (244, 272), (267, 309), (310, 289), (363, 283), (311, 297), (324, 330), (314, 313), (314, 385)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1167,1255),[0]⟩,
  ⟨(1171,1202),[9]⟩,
  ⟨(1178,1251),[22]⟩,
  ⟨(1211,1213),[3]⟩,
  ⟨(1396,1427),[1]⟩,
  ⟨(1397,1513),[7]⟩,
  ⟨(1403,1522),[14]⟩,
  ⟨(1500,1629),[18]⟩,
  ⟨(1529,1626),[6]⟩,
  ⟨(1558,1561),[2]⟩,
  ⟨(1559,1578),[19]⟩,
  ⟨(1608,1626),[28]⟩,
  ⟨(1708,1818),[4]⟩,
  ⟨(1755,1831),[16]⟩,
  ⟨(1773,1928),[25]⟩,
  ⟨(1881,1882),[10]⟩,
  ⟨(1996,2058),[23]⟩,
  ⟨(2068,2111),[5]⟩,
  ⟨(2093,2165),[27]⟩,
  ⟨(2103,2171),[12]⟩,
  ⟨(2106,2132),[8]⟩,
  ⟨(2112,2141),[15]⟩,
  ⟨(2112,2154),[11]⟩,
  ⟨(2161,2189),[24]⟩,
  ⟨(2350,2508),[20]⟩,
  ⟨(2378,2425),[26]⟩,
  ⟨(2411,2517),[21]⟩,
  ⟨(2422,2445),[13]⟩,
  ⟨(2466,2510),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1461
