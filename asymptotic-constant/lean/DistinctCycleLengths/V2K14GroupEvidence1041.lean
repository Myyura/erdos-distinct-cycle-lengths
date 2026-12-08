module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1041
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 305), (307, 310), (306, 303), (294, 306), (303, 307), (315, 305), (290, 298), (303, 305), (295, 302), (303, 295), (303, 305), (303, 305), (301, 303), (303, 305), (312, 300)]
def word : Nat → Nat := fun i => (masks0_116[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1495,1522),[3]⟩,
  ⟨(1501,1518),[7]⟩,
  ⟨(1505,1520),[13]⟩,
  ⟨(1506,1512),[35]⟩,
  ⟨(1506,1518),[45]⟩,
  ⟨(1507,1516),[44]⟩,
  ⟨(1509,1524),[1]⟩,
  ⟨(1513,1521),[12]⟩,
  ⟨(1513,1523),[24]⟩,
  ⟨(1517,1519),[0]⟩,
  ⟨(1518,1534),[29]⟩,
  ⟨(1531,1532),[15]⟩,
  ⟨(1802,1824),[11]⟩,
  ⟨(1806,1824),[19]⟩,
  ⟨(1809,1810),[36]⟩,
  ⟨(1810,1824),[5]⟩,
  ⟨(1810,1825),[2]⟩,
  ⟨(1813,1825),[56]⟩,
  ⟨(1818,1825),[8]⟩,
  ⟨(1820,1821),[43]⟩,
  ⟨(1825,1826),[31]⟩,
  ⟨(1825,1838),[16]⟩,
  ⟨(2398,2436),[9]⟩,
  ⟨(2405,2428),[53]⟩,
  ⟨(2408,2429),[4]⟩,
  ⟨(2413,2428),[48]⟩,
  ⟨(2415,2420),[33]⟩,
  ⟨(2418,2430),[23]⟩,
  ⟨(2419,2421),[46]⟩,
  ⟨(2421,2423),[39]⟩,
  ⟨(2421,2427),[51]⟩,
  ⟨(2422,2423),[22]⟩,
  ⟨(2428,2433),[41]⟩,
  ⟨(2429,2441),[30]⟩,
  ⟨(2433,2434),[14]⟩,
  ⟨(2434,2446),[17]⟩,
  ⟨(2438,2439),[27]⟩,
  ⟨(2709,2738),[25]⟩,
  ⟨(2710,2732),[47, 50]⟩,
  ⟨(2712,2724),[38]⟩,
  ⟨(2716,2721),[34]⟩,
  ⟨(2717,2735),[6]⟩,
  ⟨(2718,2729),[52]⟩,
  ⟨(2719,2727),[20]⟩,
  ⟨(2720,2721),[49]⟩,
  ⟨(2720,2730),[55]⟩,
  ⟨(2721,2739),[10]⟩,
  ⟨(2723,2738),[37]⟩,
  ⟨(2724,2736),[40]⟩,
  ⟨(2727,2728),[54]⟩,
  ⟨(2727,2736),[21]⟩,
  ⟨(2727,2746),[26]⟩,
  ⟨(2733,2738),[32]⟩,
  ⟨(2735,2743),[18]⟩,
  ⟨(2735,2750),[42]⟩,
  ⟨(2741,2753),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1041
