module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1670
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(353, 347), (356, 352), (350, 353), (294, 294), (293, 292), (287, 286), (287, 285), (288, 284), (294, 295), (292, 286), (288, 285), (289, 291), (295, 296), (290, 288), (290, 290)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1432,1444),[44]⟩,
  ⟨(1441,1451),[50]⟩,
  ⟨(1446,1448),[13]⟩,
  ⟨(1449,1455),[18]⟩,
  ⟨(1453,1457),[6]⟩,
  ⟨(1459,1463),[40]⟩,
  ⟨(1563,1573),[15]⟩,
  ⟨(1564,1571),[0]⟩,
  ⟨(1564,1579),[1]⟩,
  ⟨(1565,1582),[29]⟩,
  ⟨(1576,1577),[7]⟩,
  ⟨(1583,1585),[3]⟩,
  ⟨(1731,1735),[8]⟩,
  ⟨(1731,1743),[31]⟩,
  ⟨(1736,1744),[56]⟩,
  ⟨(1746,1752),[19]⟩,
  ⟨(1846,1861),[43]⟩,
  ⟨(1853,1868),[16]⟩,
  ⟨(1854,1864),[2]⟩,
  ⟨(1864,1873),[11]⟩,
  ⟨(1866,1872),[36]⟩,
  ⟨(1869,1872),[5]⟩,
  ⟨(2305,2321),[48]⟩,
  ⟨(2319,2323),[27]⟩,
  ⟨(2320,2330),[39]⟩,
  ⟨(2425,2441),[30]⟩,
  ⟨(2426,2449),[46]⟩,
  ⟨(2433,2446),[17]⟩,
  ⟨(2434,2448),[53]⟩,
  ⟨(2434,2449),[23]⟩,
  ⟨(2437,2443),[9]⟩,
  ⟨(2437,2446),[51]⟩,
  ⟨(2439,2456),[41]⟩,
  ⟨(2440,2445),[14]⟩,
  ⟨(2441,2456),[4]⟩,
  ⟨(2448,2454),[22]⟩,
  ⟨(2454,2461),[33]⟩,
  ⟨(2600,2610),[25]⟩,
  ⟨(2608,2620),[34]⟩,
  ⟨(2706,2728),[45]⟩,
  ⟨(2720,2735),[55]⟩,
  ⟨(2723,2746),[47]⟩,
  ⟨(2724,2732),[12]⟩,
  ⟨(2724,2743),[37, 54]⟩,
  ⟨(2725,2740),[10, 32]⟩,
  ⟨(2726,2732),[24]⟩,
  ⟨(2726,2745),[21]⟩,
  ⟨(2727,2739),[52]⟩,
  ⟨(2729,2741),[42]⟩,
  ⟨(2729,2742),[28]⟩,
  ⟨(2730,2742),[35]⟩,
  ⟨(2731,2742),[49]⟩,
  ⟨(2733,2740),[26]⟩,
  ⟨(2736,2745),[38]⟩,
  ⟨(2742,2747),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1670
