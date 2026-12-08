module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1599
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 243), (292, 277), (297, 271), (300, 315), (263, 286), (314, 312), (311, 312), (317, 315), (315, 311), (315, 318), (320, 316), (316, 312), (317, 312), (321, 307), (323, 311)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1423,1440),[3]⟩,
  ⟨(1425,1435),[1]⟩,
  ⟨(1460,1482),[15]⟩,
  ⟨(1465,1469),[29]⟩,
  ⟨(1483,1534),[7]⟩,
  ⟨(1486,1540),[0]⟩,
  ⟨(1511,1543),[40]⟩,
  ⟨(1527,1535),[18]⟩,
  ⟨(1555,1579),[13]⟩,
  ⟨(1556,1593),[6]⟩,
  ⟨(1569,1583),[44]⟩,
  ⟨(1572,1583),[50]⟩,
  ⟨(1733,1769),[2]⟩,
  ⟨(1742,1750),[11]⟩,
  ⟨(1770,1791),[36]⟩,
  ⟨(1774,1794),[16]⟩,
  ⟨(1790,1853),[5]⟩,
  ⟨(1809,1855),[43]⟩,
  ⟨(1824,1850),[31]⟩,
  ⟨(1832,1855),[19]⟩,
  ⟨(1873,1896),[8]⟩,
  ⟨(1876,1912),[56]⟩,
  ⟨(2354,2385),[9]⟩,
  ⟨(2367,2386),[4]⟩,
  ⟨(2370,2396),[46]⟩,
  ⟨(2373,2393),[53]⟩,
  ⟨(2386,2441),[22]⟩,
  ⟨(2396,2420),[41]⟩,
  ⟨(2397,2425),[30]⟩,
  ⟨(2399,2421),[17]⟩,
  ⟨(2401,2422),[23]⟩,
  ⟨(2402,2413),[33]⟩,
  ⟨(2417,2497),[14]⟩,
  ⟨(2428,2489),[51]⟩,
  ⟨(2464,2476),[27]⟩,
  ⟨(2470,2475),[39]⟩,
  ⟨(2503,2530),[48]⟩,
  ⟨(2674,2706),[12]⟩,
  ⟨(2674,2709),[10]⟩,
  ⟨(2675,2718),[52]⟩,
  ⟨(2680,2706),[45]⟩,
  ⟨(2687,2705),[54]⟩,
  ⟨(2690,2701),[47]⟩,
  ⟨(2701,2738),[35]⟩,
  ⟨(2703,2744),[24]⟩,
  ⟨(2704,2754),[42]⟩,
  ⟨(2705,2751),[28]⟩,
  ⟨(2708,2741),[21]⟩,
  ⟨(2709,2730),[38]⟩,
  ⟨(2711,2738),[20]⟩,
  ⟨(2712,2742),[32]⟩,
  ⟨(2714,2737),[37]⟩,
  ⟨(2716,2736),[26]⟩,
  ⟨(2735,2814),[49]⟩,
  ⟨(2740,2806),[55]⟩,
  ⟨(2775,2792),[34]⟩,
  ⟨(2777,2786),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1599
