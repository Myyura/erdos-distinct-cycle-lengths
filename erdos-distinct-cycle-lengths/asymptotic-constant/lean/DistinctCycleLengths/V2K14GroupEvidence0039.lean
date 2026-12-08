module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R39
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (240, 241), (288, 289), (292, 292), (312, 310), (312, 313), (312, 313), (312, 313), (312, 313), (304, 307), (300, 301), (296, 296), (312, 313), (328, 329), (312, 307)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1448,1452),[7]⟩,
  ⟨(1452,1458),[29]⟩,
  ⟨(1463,1464),[0]⟩,
  ⟨(1496,1498),[1]⟩,
  ⟨(1496,1500),[15]⟩,
  ⟨(1516,1518),[40]⟩,
  ⟨(1524,1530),[50]⟩,
  ⟨(1528,1530),[3]⟩,
  ⟨(1539,1544),[18]⟩,
  ⟨(1540,1541),[44]⟩,
  ⟨(1560,1564),[13]⟩,
  ⟨(1575,1576),[6]⟩,
  ⟨(1756,1764),[43]⟩,
  ⟨(1759,1760),[16]⟩,
  ⟨(1776,1778),[11]⟩,
  ⟨(1792,1798),[5]⟩,
  ⟨(1796,1802),[36]⟩,
  ⟨(1840,1842),[19]⟩,
  ⟨(1852,1853),[56]⟩,
  ⟨(1853,1856),[2]⟩,
  ⟨(1855,1856),[8]⟩,
  ⟨(1860,1864),[31]⟩,
  ⟨(2364,2367),[51]⟩,
  ⟨(2368,2374),[23]⟩,
  ⟨(2372,2378),[33]⟩,
  ⟨(2384,2388),[17]⟩,
  ⟨(2388,2396),[41]⟩,
  ⟨(2400,2401),[14]⟩,
  ⟨(2412,2413),[46]⟩,
  ⟨(2415,2416),[4]⟩,
  ⟨(2428,2434),[53]⟩,
  ⟨(2436,2439),[30]⟩,
  ⟨(2445,2448),[27]⟩,
  ⟨(2448,2449),[22]⟩,
  ⟨(2464,2468),[9]⟩,
  ⟨(2467,2468),[39]⟩,
  ⟨(2492,2502),[48]⟩,
  ⟨(2664,2668),[26]⟩,
  ⟨(2679,2680),[20]⟩,
  ⟨(2684,2687),[37]⟩,
  ⟨(2684,2690),[38]⟩,
  ⟨(2692,2693),[54]⟩,
  ⟨(2692,2702),[55]⟩,
  ⟨(2696,2697),[28]⟩,
  ⟨(2700,2701),[32]⟩,
  ⟨(2708,2713),[49]⟩,
  ⟨(2708,2716),[47]⟩,
  ⟨(2712,2720),[21]⟩,
  ⟨(2727,2728),[10]⟩,
  ⟨(2728,2729),[24]⟩,
  ⟨(2748,2751),[42]⟩,
  ⟨(2756,2757),[52]⟩,
  ⟨(2759,2760),[12]⟩,
  ⟨(2764,2774),[35]⟩,
  ⟨(2772,2780),[45]⟩,
  ⟨(2776,2780),[25]⟩,
  ⟨(2780,2781),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R39
