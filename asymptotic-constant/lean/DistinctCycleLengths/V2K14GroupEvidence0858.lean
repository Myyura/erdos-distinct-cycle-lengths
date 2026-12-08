module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R858
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(256, 264), (248, 249), (256, 264), (319, 320), (319, 320), (311, 304), (311, 304), (311, 312), (317, 317), (318, 318), (319, 320), (319, 320), (319, 320), (319, 320), (319, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1445,1448),[0]⟩,
  ⟨(1451,1454),[7]⟩,
  ⟨(1452,1455),[29]⟩,
  ⟨(1453,1457),[1]⟩,
  ⟨(1461,1480),[15]⟩,
  ⟨(1467,1485),[3]⟩,
  ⟨(1565,1578),[44]⟩,
  ⟨(1568,1579),[13]⟩,
  ⟨(1584,1587),[50]⟩,
  ⟨(1585,1588),[6]⟩,
  ⟨(1594,1598),[40]⟩,
  ⟨(1595,1599),[18]⟩,
  ⟨(1763,1767),[43]⟩,
  ⟨(1770,1774),[5]⟩,
  ⟨(1772,1776),[16]⟩,
  ⟨(1772,1777),[11]⟩,
  ⟨(1780,1799),[2]⟩,
  ⟨(1785,1803),[36]⟩,
  ⟨(1876,1888),[8]⟩,
  ⟨(1886,1897),[31]⟩,
  ⟨(1904,1909),[19]⟩,
  ⟨(1913,1917),[56]⟩,
  ⟨(2400,2405),[4]⟩,
  ⟨(2400,2406),[23]⟩,
  ⟨(2401,2405),[30]⟩,
  ⟨(2402,2408),[14]⟩,
  ⟨(2402,2409),[17]⟩,
  ⟨(2407,2411),[51]⟩,
  ⟨(2407,2412),[33]⟩,
  ⟨(2408,2413),[9]⟩,
  ⟨(2409,2414),[46]⟩,
  ⟨(2409,2415),[41]⟩,
  ⟨(2417,2438),[53]⟩,
  ⟨(2424,2444),[22]⟩,
  ⟨(2515,2525),[48]⟩,
  ⟨(2527,2536),[27]⟩,
  ⟨(2541,2546),[39]⟩,
  ⟨(2718,2723),[37]⟩,
  ⟨(2718,2724),[47]⟩,
  ⟨(2719,2725),[10]⟩,
  ⟨(2719,2726),[21]⟩,
  ⟨(2720,2726),[32, 45]⟩,
  ⟨(2720,2727),[55]⟩,
  ⟨(2721,2727),[12]⟩,
  ⟨(2721,2729),[26]⟩,
  ⟨(2726,2731),[35, 49]⟩,
  ⟨(2726,2732),[38]⟩,
  ⟨(2727,2732),[24]⟩,
  ⟨(2727,2733),[20]⟩,
  ⟨(2728,2734),[54]⟩,
  ⟨(2729,2736),[28]⟩,
  ⟨(2736,2757),[42]⟩,
  ⟨(2742,2762),[52]⟩,
  ⟨(2834,2844),[34]⟩,
  ⟨(2837,2845),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R858
