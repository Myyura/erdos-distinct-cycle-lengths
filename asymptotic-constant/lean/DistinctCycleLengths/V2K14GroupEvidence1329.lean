module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1329
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 291), (250, 246), (280, 291), (321, 316), (321, 316), (290, 270), (290, 270), (314, 310), (317, 311), (318, 313), (321, 316), (321, 316), (321, 316), (321, 316), (320, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1432,1454),[0]⟩,
  ⟨(1434,1458),[7]⟩,
  ⟨(1436,1459),[29]⟩,
  ⟨(1439,1462),[1]⟩,
  ⟨(1484,1539),[44]⟩,
  ⟨(1488,1543),[13]⟩,
  ⟨(1516,1524),[15]⟩,
  ⟨(1519,1525),[3]⟩,
  ⟨(1566,1591),[50]⟩,
  ⟨(1568,1593),[6]⟩,
  ⟨(1577,1602),[40]⟩,
  ⟨(1579,1604),[18]⟩,
  ⟨(1746,1773),[43]⟩,
  ⟨(1750,1779),[5]⟩,
  ⟨(1754,1782),[16]⟩,
  ⟨(1755,1783),[11]⟩,
  ⟨(1792,1852),[8]⟩,
  ⟨(1801,1861),[31]⟩,
  ⟨(1836,1839),[2]⟩,
  ⟨(1837,1838),[36]⟩,
  ⟨(1885,1915),[19]⟩,
  ⟨(1892,1922),[56]⟩,
  ⟨(2375,2413),[4]⟩,
  ⟨(2376,2413),[30]⟩,
  ⟨(2376,2414),[23]⟩,
  ⟨(2378,2417),[51]⟩,
  ⟨(2379,2418),[33]⟩,
  ⟨(2380,2417),[14]⟩,
  ⟨(2381,2418),[17]⟩,
  ⟨(2381,2420),[9]⟩,
  ⟨(2383,2421),[46]⟩,
  ⟨(2384,2422),[41]⟩,
  ⟨(2422,2492),[48]⟩,
  ⟨(2435,2505),[27]⟩,
  ⟨(2469,2476),[53]⟩,
  ⟨(2472,2481),[22]⟩,
  ⟨(2513,2553),[39]⟩,
  ⟨(2688,2731),[37]⟩,
  ⟨(2689,2732),[47]⟩,
  ⟨(2691,2734),[10]⟩,
  ⟨(2692,2735),[21]⟩,
  ⟨(2693,2735),[32, 45]⟩,
  ⟨(2694,2736),[55]⟩,
  ⟨(2694,2738),[35, 49]⟩,
  ⟨(2695,2737),[12]⟩,
  ⟨(2695,2739),[38]⟩,
  ⟨(2696,2740),[24]⟩,
  ⟨(2697,2739),[26]⟩,
  ⟨(2697,2741),[20]⟩,
  ⟨(2699,2742),[54]⟩,
  ⟨(2702,2745),[28]⟩,
  ⟨(2737,2812),[34]⟩,
  ⟨(2741,2816),[25]⟩,
  ⟨(2784,2796),[42]⟩,
  ⟨(2785,2799),[52]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1329
