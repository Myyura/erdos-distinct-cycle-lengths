module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1423
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(263, 271), (357, 386), (283, 268), (276, 273), (137, 135), (276, 273), (276, 283), (355, 387), (338, 310), (340, 324), (263, 266), (287, 295)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(900,941),[13]⟩,
  ⟨(975,1044),[14]⟩,
  ⟨(1102,1117),[2]⟩,
  ⟨(1107,1109),[0]⟩,
  ⟨(1382,1388),[21]⟩,
  ⟨(1386,1393),[3]⟩,
  ⟨(1485,1517),[12]⟩,
  ⟨(1558,1609),[15]⟩,
  ⟨(1634,1637),[1]⟩,
  ⟨(1638,1654),[9]⟩,
  ⟨(1647,1658),[7]⟩,
  ⟨(1647,1668),[19]⟩,
  ⟨(1654,1658),[17]⟩,
  ⟨(1671,1687),[18]⟩,
  ⟨(1677,1678),[8]⟩,
  ⟨(1910,1915),[23]⟩,
  ⟨(1912,1938),[5]⟩,
  ⟨(1932,1939),[24]⟩,
  ⟨(1936,1957),[4]⟩,
  ⟨(1939,1949),[22]⟩,
  ⟨(1943,1957),[6]⟩,
  ⟨(2002,2052),[11]⟩,
  ⟨(2086,2136),[16]⟩,
  ⟨(2197,2209),[10]⟩,
  ⟨(2204,2229),[20]⟩,
  ⟨(2501,2504),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1423
