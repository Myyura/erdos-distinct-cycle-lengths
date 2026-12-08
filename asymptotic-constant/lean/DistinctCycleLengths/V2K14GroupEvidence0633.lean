module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R633
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 250), (310, 311), (310, 311), (258, 258), (258, 258), (320, 321), (320, 321), (309, 312), (319, 318), (319, 319), (320, 321), (320, 321), (320, 321), (320, 321), (320, 320)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1445,1452),[15]⟩,
  ⟨(1455,1458),[3]⟩,
  ⟨(1455,1459),[29]⟩,
  ⟨(1456,1461),[1]⟩,
  ⟨(1475,1477),[40]⟩,
  ⟨(1476,1478),[18]⟩,
  ⟨(1569,1575),[0]⟩,
  ⟨(1579,1582),[7]⟩,
  ⟨(1587,1591),[50]⟩,
  ⟨(1588,1592),[6]⟩,
  ⟨(1599,1602),[44]⟩,
  ⟨(1600,1605),[13]⟩,
  ⟨(1765,1772),[2]⟩,
  ⟨(1774,1777),[36]⟩,
  ⟨(1776,1781),[16]⟩,
  ⟨(1776,1782),[11]⟩,
  ⟨(1784,1788),[19]⟩,
  ⟨(1795,1798),[31]⟩,
  ⟨(1888,1895),[43]⟩,
  ⟨(1899,1903),[5]⟩,
  ⟨(1908,1913),[8]⟩,
  ⟨(1919,1923),[56]⟩,
  ⟨(2404,2411),[4]⟩,
  ⟨(2404,2412),[23, 30]⟩,
  ⟨(2404,2413),[53]⟩,
  ⟨(2405,2413),[17]⟩,
  ⟨(2414,2417),[33]⟩,
  ⟨(2415,2420),[22]⟩,
  ⟨(2415,2421),[9, 46]⟩,
  ⟨(2415,2422),[41]⟩,
  ⟨(2423,2427),[39]⟩,
  ⟨(2436,2441),[27]⟩,
  ⟨(2529,2538),[14]⟩,
  ⟨(2538,2542),[51]⟩,
  ⟨(2547,2554),[48]⟩,
  ⟨(2723,2730),[37]⟩,
  ⟨(2723,2731),[47]⟩,
  ⟨(2724,2731),[32]⟩,
  ⟨(2724,2732),[10]⟩,
  ⟨(2724,2733),[21, 42]⟩,
  ⟨(2724,2734),[45]⟩,
  ⟨(2725,2734),[26]⟩,
  ⟨(2725,2735),[12]⟩,
  ⟨(2734,2738),[38]⟩,
  ⟨(2734,2739),[52]⟩,
  ⟨(2734,2740),[35]⟩,
  ⟨(2735,2739),[20]⟩,
  ⟨(2735,2741),[24]⟩,
  ⟨(2735,2742),[54]⟩,
  ⟨(2736,2744),[28]⟩,
  ⟨(2743,2748),[34]⟩,
  ⟨(2744,2751),[25]⟩,
  ⟨(2848,2858),[55]⟩,
  ⟨(2858,2863),[49]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R633
