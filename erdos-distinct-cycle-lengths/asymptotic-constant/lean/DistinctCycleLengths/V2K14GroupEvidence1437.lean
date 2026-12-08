module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1437
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 276), (316, 329), (264, 261), (295, 297), (308, 313), (365, 337), (297, 308), (300, 311), (288, 292), (306, 300), (332, 330), (321, 327)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1191,1211),[26]⟩,
  ⟨(1212,1229),[8]⟩,
  ⟨(1223,1248),[1]⟩,
  ⟨(1227,1251),[3]⟩,
  ⟨(1411,1434),[7]⟩,
  ⟨(1432,1445),[18]⟩,
  ⟨(1457,1485),[0]⟩,
  ⟨(1530,1555),[2]⟩,
  ⟨(1543,1550),[14]⟩,
  ⟨(1588,1600),[16]⟩,
  ⟨(1597,1606),[25]⟩,
  ⟨(1602,1621),[6]⟩,
  ⟨(1817,1842),[5]⟩,
  ⟨(1819,1851),[10]⟩,
  ⟨(1827,1856),[19]⟩,
  ⟨(1830,1838),[22]⟩,
  ⟨(2054,2080),[27]⟩,
  ⟨(2100,2130),[9]⟩,
  ⟨(2121,2141),[20]⟩,
  ⟨(2127,2150),[28]⟩,
  ⟨(2134,2139),[11]⟩,
  ⟨(2165,2185),[23]⟩,
  ⟨(2177,2191),[12]⟩,
  ⟨(2180,2190),[4]⟩,
  ⟨(2420,2438),[13]⟩,
  ⟨(2421,2428),[24]⟩,
  ⟨(2434,2478),[21]⟩,
  ⟨(2441,2447),[17]⟩,
  ⟨(2466,2483),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1437
