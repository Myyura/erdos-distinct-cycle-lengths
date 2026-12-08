module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1658
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(352, 345), (348, 342), (349, 345), (293, 296), (305, 303), (286, 284), (287, 286), (282, 284), (291, 294), (295, 296), (291, 285), (282, 284), (288, 290), (297, 291), (284, 282)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1433,1443),[44]⟩,
  ⟨(1435,1440),[13]⟩,
  ⟨(1441,1442),[6]⟩,
  ⟨(1441,1443),[50]⟩,
  ⟨(1457,1470),[18]⟩,
  ⟨(1463,1469),[40]⟩,
  ⟨(1539,1550),[0]⟩,
  ⟨(1549,1556),[7]⟩,
  ⟨(1555,1567),[15]⟩,
  ⟨(1563,1574),[29]⟩,
  ⟨(1567,1589),[1]⟩,
  ⟨(1577,1585),[3]⟩,
  ⟨(1712,1714),[8]⟩,
  ⟨(1728,1737),[56]⟩,
  ⟨(1750,1752),[19]⟩,
  ⟨(1756,1763),[31]⟩,
  ⟨(1836,1851),[43]⟩,
  ⟨(1836,1855),[16]⟩,
  ⟨(1848,1860),[5]⟩,
  ⟨(1848,1861),[11]⟩,
  ⟨(1850,1869),[2]⟩,
  ⟨(1860,1862),[36]⟩,
  ⟨(2310,2316),[27]⟩,
  ⟨(2310,2317),[48]⟩,
  ⟨(2329,2330),[39]⟩,
  ⟨(2402,2416),[14]⟩,
  ⟨(2414,2425),[23]⟩,
  ⟨(2414,2427),[51]⟩,
  ⟨(2418,2428),[30]⟩,
  ⟨(2426,2437),[4]⟩,
  ⟨(2428,2445),[22]⟩,
  ⟨(2428,2458),[46]⟩,
  ⟨(2430,2442),[41]⟩,
  ⟨(2432,2444),[53]⟩,
  ⟨(2432,2449),[9]⟩,
  ⟨(2432,2452),[17]⟩,
  ⟨(2450,2455),[33]⟩,
  ⟨(2607,2614),[25]⟩,
  ⟨(2611,2615),[34]⟩,
  ⟨(2699,2721),[28]⟩,
  ⟨(2701,2715),[24]⟩,
  ⟨(2703,2715),[12]⟩,
  ⟨(2703,2719),[55]⟩,
  ⟨(2709,2714),[37]⟩,
  ⟨(2709,2727),[10]⟩,
  ⟨(2709,2729),[49]⟩,
  ⟨(2713,2722),[42]⟩,
  ⟨(2713,2724),[26]⟩,
  ⟨(2713,2729),[21]⟩,
  ⟨(2713,2732),[54]⟩,
  ⟨(2719,2744),[45]⟩,
  ⟨(2723,2736),[20]⟩,
  ⟨(2723,2738),[47]⟩,
  ⟨(2723,2739),[32]⟩,
  ⟨(2725,2746),[52]⟩,
  ⟨(2727,2738),[35]⟩,
  ⟨(2737,2747),[38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1658
