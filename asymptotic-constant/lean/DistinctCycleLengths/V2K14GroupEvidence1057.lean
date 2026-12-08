module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1057
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(231, 340), (289, 248), (241, 319), (313, 314), (313, 314), (313, 253), (323, 248), (313, 302), (313, 314), (313, 314), (337, 338), (313, 314), (313, 319), (313, 314), (313, 302)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1411,1606),[3]⟩,
  ⟨(1419,1479),[0]⟩,
  ⟨(1435,1613),[15]⟩,
  ⟨(1448,1469),[7]⟩,
  ⟨(1448,1575),[13]⟩,
  ⟨(1455,1599),[44]⟩,
  ⟨(1459,1469),[29]⟩,
  ⟨(1464,1469),[1]⟩,
  ⟨(1551,1565),[6]⟩,
  ⟨(1565,1575),[40]⟩,
  ⟨(1582,1589),[18, 50]⟩,
  ⟨(1724,1891),[2]⟩,
  ⟨(1724,1915),[36]⟩,
  ⟨(1733,1888),[8]⟩,
  ⟨(1757,1888),[31]⟩,
  ⟨(1762,1792),[5]⟩,
  ⟨(1772,1788),[11]⟩,
  ⟨(1774,1806),[43]⟩,
  ⟨(1790,1806),[16]⟩,
  ⟨(1901,1902),[19, 56]⟩,
  ⟨(2360,2392),[30]⟩,
  ⟨(2360,2416),[9]⟩,
  ⟨(2371,2408),[14]⟩,
  ⟨(2374,2560),[22, 53]⟩,
  ⟨(2387,2408),[4]⟩,
  ⟨(2395,2408),[33]⟩,
  ⟨(2397,2442),[17, 51]⟩,
  ⟨(2402,2538),[27, 48]⟩,
  ⟨(2408,2411),[41]⟩,
  ⟨(2422,2423),[23, 46]⟩,
  ⟨(2488,2504),[39]⟩,
  ⟨(2663,2838),[42]⟩,
  ⟨(2673,2711),[12]⟩,
  ⟨(2673,2735),[35]⟩,
  ⟨(2680,2721),[32]⟩,
  ⟨(2680,2827),[34]⟩,
  ⟨(2687,2869),[52]⟩,
  ⟨(2696,2721),[37]⟩,
  ⟨(2697,2742),[24, 45]⟩,
  ⟨(2699,2731),[38]⟩,
  ⟨(2701,2711),[10]⟩,
  ⟨(2711,2851),[25]⟩,
  ⟨(2716,2755),[20, 55]⟩,
  ⟨(2721,2745),[26, 49]⟩,
  ⟨(2735,2742),[28, 47]⟩,
  ⟨(2737,2745),[21, 54]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1057
