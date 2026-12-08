module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R839
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 244), (265, 296), (261, 292), (280, 250), (288, 258), (318, 319), (310, 311), (318, 319), (311, 310), (324, 323), (318, 319), (318, 319), (318, 319), (318, 319), (318, 319)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1419,1424),[15]⟩,
  ⟨(1420,1423),[3]⟩,
  ⟨(1423,1428),[1]⟩,
  ⟨(1429,1432),[29]⟩,
  ⟨(1465,1522),[18]⟩,
  ⟨(1469,1528),[40]⟩,
  ⟨(1472,1537),[0]⟩,
  ⟨(1473,1536),[7]⟩,
  ⟨(1582,1587),[13]⟩,
  ⟨(1583,1586),[6]⟩,
  ⟨(1588,1591),[44]⟩,
  ⟨(1589,1590),[50]⟩,
  ⟨(1733,1739),[16]⟩,
  ⟨(1736,1738),[36]⟩,
  ⟨(1745,1751),[2]⟩,
  ⟨(1749,1755),[11]⟩,
  ⟨(1775,1833),[19]⟩,
  ⟨(1780,1838),[31]⟩,
  ⟨(1783,1847),[5]⟩,
  ⟨(1804,1868),[43]⟩,
  ⟨(1893,1897),[8]⟩,
  ⟨(1914,1918),[56]⟩,
  ⟨(2358,2364),[17]⟩,
  ⟨(2365,2367),[33]⟩,
  ⟨(2366,2372),[9, 22]⟩,
  ⟨(2370,2376),[4, 23]⟩,
  ⟨(2371,2377),[30]⟩,
  ⟨(2375,2381),[41]⟩,
  ⟨(2387,2393),[53]⟩,
  ⟨(2391,2397),[46]⟩,
  ⟨(2414,2468),[27]⟩,
  ⟨(2417,2475),[39]⟩,
  ⟨(2425,2489),[51]⟩,
  ⟨(2434,2502),[14]⟩,
  ⟨(2535,2539),[48]⟩,
  ⟨(2669,2674),[20]⟩,
  ⟨(2675,2678),[38]⟩,
  ⟨(2676,2683),[24]⟩,
  ⟨(2680,2687),[21]⟩,
  ⟨(2682,2687),[35]⟩,
  ⟨(2684,2691),[26]⟩,
  ⟨(2686,2691),[37]⟩,
  ⟨(2690,2695),[32]⟩,
  ⟨(2691,2700),[12]⟩,
  ⟨(2695,2704),[28]⟩,
  ⟨(2696,2703),[10]⟩,
  ⟨(2697,2704),[42, 45]⟩,
  ⟨(2698,2703),[52]⟩,
  ⟨(2701,2708),[54]⟩,
  ⟨(2702,2707),[47]⟩,
  ⟨(2724,2779),[25]⟩,
  ⟨(2728,2785),[34]⟩,
  ⟨(2750,2817),[55]⟩,
  ⟨(2751,2816),[49]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R839
