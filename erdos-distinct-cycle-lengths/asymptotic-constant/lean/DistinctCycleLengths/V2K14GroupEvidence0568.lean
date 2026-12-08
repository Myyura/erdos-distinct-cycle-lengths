module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R568
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(247, 247), (309, 308), (309, 308), (258, 257), (258, 257), (320, 319), (320, 319), (320, 319), (320, 319), (320, 319), (320, 319), (320, 319), (304, 303), (320, 319), (320, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1434,1438),[3]⟩,
  ⟨(1450,1454),[1, 15, 29]⟩,
  ⟨(1455,1460),[40]⟩,
  ⟨(1471,1476),[18]⟩,
  ⟨(1573,1578),[0, 7]⟩,
  ⟨(1579,1584),[6, 13]⟩,
  ⟨(1595,1600),[44, 50]⟩,
  ⟨(1753,1758),[11]⟩,
  ⟨(1769,1774),[2, 16, 36]⟩,
  ⟨(1774,1780),[19]⟩,
  ⟨(1790,1796),[31]⟩,
  ⟨(1876,1882),[5]⟩,
  ⟨(1892,1898),[43]⟩,
  ⟨(1898,1904),[56]⟩,
  ⟨(1914,1920),[8]⟩,
  ⟨(2390,2398),[33]⟩,
  ⟨(2391,2398),[4, 22, 41, 53]⟩,
  ⟨(2406,2414),[17]⟩,
  ⟨(2407,2414),[9, 23, 30, 46]⟩,
  ⟨(2412,2420),[27]⟩,
  ⟨(2428,2436),[39]⟩,
  ⟨(2514,2522),[14]⟩,
  ⟨(2530,2538),[51]⟩,
  ⟨(2536,2544),[48]⟩,
  ⟨(2709,2718),[20, 26]⟩,
  ⟨(2710,2718),[12, 21, 28, 35, 42, 47, 54]⟩,
  ⟨(2725,2734),[32, 38]⟩,
  ⟨(2726,2734),[10, 24, 37, 45, 52]⟩,
  ⟨(2731,2740),[34]⟩,
  ⟨(2747,2756),[25]⟩,
  ⟨(2833,2842),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R568
