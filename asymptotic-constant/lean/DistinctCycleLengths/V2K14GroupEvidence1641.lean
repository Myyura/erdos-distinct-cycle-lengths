module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1641
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(254, 269), (349, 310), (276, 266), (273, 269), (166, 158), (286, 275), (286, 286), (344, 322), (331, 371), (321, 351), (257, 266), (299, 300)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(901,947),[14]⟩,
  ⟨(909,988),[13]⟩,
  ⟨(1102,1104),[0]⟩,
  ⟨(1127,1128),[2]⟩,
  ⟨(1380,1408),[7]⟩,
  ⟨(1386,1390),[17]⟩,
  ⟨(1467,1541),[15]⟩,
  ⟨(1523,1583),[12]⟩,
  ⟨(1626,1655),[5]⟩,
  ⟨(1631,1632),[1]⟩,
  ⟨(1643,1649),[3]⟩,
  ⟨(1657,1661),[21]⟩,
  ⟨(1657,1672),[23]⟩,
  ⟨(1671,1697),[4]⟩,
  ⟨(1695,1699),[22]⟩,
  ⟨(1904,1907),[19]⟩,
  ⟨(1916,1929),[9]⟩,
  ⟨(1941,1946),[20]⟩,
  ⟨(1946,1952),[18]⟩,
  ⟨(1952,1958),[8]⟩,
  ⟨(1957,1964),[10]⟩,
  ⟨(1994,2071),[16]⟩,
  ⟨(2027,2087),[11]⟩,
  ⟨(2198,2205),[6]⟩,
  ⟨(2213,2238),[24]⟩,
  ⟨(2450,2466),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1641
