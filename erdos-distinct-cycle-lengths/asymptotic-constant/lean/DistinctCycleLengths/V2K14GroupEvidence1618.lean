module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1618
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(249, 248), (254, 264), (247, 247), (302, 307), (313, 317), (309, 303), (303, 310), (314, 314), (320, 317), (321, 330), (316, 319), (318, 320), (319, 324), (321, 312), (325, 324)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1428,1435),[15]⟩,
  ⟨(1435,1452),[29]⟩,
  ⟨(1440,1451),[1]⟩,
  ⟨(1443,1459),[0]⟩,
  ⟨(1448,1451),[7]⟩,
  ⟨(1448,1453),[3]⟩,
  ⟨(1569,1570),[13]⟩,
  ⟨(1573,1598),[40]⟩,
  ⟨(1574,1586),[44]⟩,
  ⟨(1577,1579),[18]⟩,
  ⟨(1589,1600),[50]⟩,
  ⟨(1591,1599),[6]⟩,
  ⟨(1749,1772),[16]⟩,
  ⟨(1757,1769),[36]⟩,
  ⟨(1761,1777),[43]⟩,
  ⟨(1762,1769),[2]⟩,
  ⟨(1762,1776),[11]⟩,
  ⟨(1764,1774),[5]⟩,
  ⟨(1869,1879),[31]⟩,
  ⟨(1884,1898),[19]⟩,
  ⟨(1888,1889),[8]⟩,
  ⟨(1920,1929),[56]⟩,
  ⟨(2370,2383),[30]⟩,
  ⟨(2370,2390),[17]⟩,
  ⟨(2374,2380),[9]⟩,
  ⟨(2382,2392),[23]⟩,
  ⟨(2385,2409),[33]⟩,
  ⟨(2387,2415),[41]⟩,
  ⟨(2397,2418),[4]⟩,
  ⟨(2397,2419),[53]⟩,
  ⟨(2398,2399),[22]⟩,
  ⟨(2404,2431),[51]⟩,
  ⟨(2407,2408),[14]⟩,
  ⟨(2408,2417),[46]⟩,
  ⟨(2505,2524),[27]⟩,
  ⟨(2523,2529),[48]⟩,
  ⟨(2534,2541),[39]⟩,
  ⟨(2689,2695),[24]⟩,
  ⟨(2691,2698),[35]⟩,
  ⟨(2692,2715),[26]⟩,
  ⟨(2693,2700),[45]⟩,
  ⟨(2697,2707),[12]⟩,
  ⟨(2698,2715),[21]⟩,
  ⟨(2699,2724),[38]⟩,
  ⟨(2699,2729),[20]⟩,
  ⟨(2706,2718),[32]⟩,
  ⟨(2706,2734),[37]⟩,
  ⟨(2713,2721),[28]⟩,
  ⟨(2713,2740),[55]⟩,
  ⟨(2715,2736),[47]⟩,
  ⟨(2716,2726),[42]⟩,
  ⟨(2718,2756),[54]⟩,
  ⟨(2719,2723),[10]⟩,
  ⟨(2730,2734),[52]⟩,
  ⟨(2732,2740),[49]⟩,
  ⟨(2816,2819),[25]⟩,
  ⟨(2826,2846),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1618
