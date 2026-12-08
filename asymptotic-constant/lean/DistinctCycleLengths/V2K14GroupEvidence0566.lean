module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R566
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (303, 304), (302, 303), (304, 305), (304, 306), (304, 305), (302, 303), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (302, 303), (304, 305), (304, 305)]
def word : Nat → Nat := fun i => (masks0_116[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1515,1520),[3, 7]⟩,
  ⟨(1516,1521),[35]⟩,
  ⟨(1517,1522),[29]⟩,
  ⟨(1518,1523),[1, 13, 24]⟩,
  ⟨(1518,1524),[0, 12]⟩,
  ⟨(1519,1525),[15]⟩,
  ⟨(1520,1525),[44]⟩,
  ⟨(1520,1526),[45]⟩,
  ⟨(1817,1823),[5]⟩,
  ⟨(1820,1826),[11]⟩,
  ⟨(1820,1827),[19]⟩,
  ⟨(1821,1827),[16]⟩,
  ⟨(1821,1828),[8]⟩,
  ⟨(1822,1828),[36, 56]⟩,
  ⟨(1822,1829),[43]⟩,
  ⟨(1823,1829),[31]⟩,
  ⟨(1824,1831),[2]⟩,
  ⟨(2425,2434),[4]⟩,
  ⟨(2426,2434),[33]⟩,
  ⟨(2427,2435),[41, 51]⟩,
  ⟨(2427,2436),[48]⟩,
  ⟨(2428,2436),[22]⟩,
  ⟨(2428,2437),[14, 23]⟩,
  ⟨(2429,2437),[9, 27]⟩,
  ⟨(2429,2438),[17]⟩,
  ⟨(2430,2438),[46]⟩,
  ⟨(2430,2439),[39, 53]⟩,
  ⟨(2431,2440),[30]⟩,
  ⟨(2729,2738),[49]⟩,
  ⟨(2729,2739),[47]⟩,
  ⟨(2730,2739),[20]⟩,
  ⟨(2730,2740),[21]⟩,
  ⟨(2731,2740),[28]⟩,
  ⟨(2731,2741),[6, 10, 26]⟩,
  ⟨(2732,2741),[38, 54]⟩,
  ⟨(2732,2742),[34, 37, 55]⟩,
  ⟨(2733,2742),[40, 52]⟩,
  ⟨(2733,2743),[32, 42, 50]⟩,
  ⟨(2734,2744),[25]⟩,
  ⟨(2735,2744),[18]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R566
