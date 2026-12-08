module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1102
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 252), (249, 252), (251, 252), (311, 312), (312, 303), (323, 324), (314, 316), (289, 321), (338, 336), (317, 316), (299, 324), (323, 324), (311, 312), (328, 329), (324, 300)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1401,1461),[15]⟩,
  ⟨(1427,1441),[0]⟩,
  ⟨(1451,1456),[29]⟩,
  ⟨(1452,1454),[1]⟩,
  ⟨(1455,1463),[3]⟩,
  ⟨(1484,1488),[7]⟩,
  ⟨(1566,1621),[50]⟩,
  ⟨(1567,1574),[40]⟩,
  ⟨(1568,1574),[18]⟩,
  ⟨(1577,1580),[44]⟩,
  ⟨(1590,1598),[6]⟩,
  ⟨(1599,1605),[13]⟩,
  ⟨(1728,1789),[43]⟩,
  ⟨(1748,1756),[16]⟩,
  ⟨(1755,1757),[2]⟩,
  ⟨(1767,1769),[11]⟩,
  ⟨(1791,1792),[36]⟩,
  ⟨(1791,1797),[5]⟩,
  ⟨(1860,1908),[19]⟩,
  ⟨(1900,1905),[31]⟩,
  ⟨(1902,1905),[56]⟩,
  ⟨(1911,1921),[8]⟩,
  ⟨(2353,2404),[53]⟩,
  ⟨(2353,2409),[17]⟩,
  ⟨(2380,2393),[30]⟩,
  ⟨(2383,2445),[23]⟩,
  ⟨(2388,2392),[4]⟩,
  ⟨(2398,2414),[14]⟩,
  ⟨(2400,2403),[46]⟩,
  ⟨(2404,2413),[41]⟩,
  ⟨(2407,2412),[33]⟩,
  ⟨(2413,2417),[22]⟩,
  ⟨(2415,2420),[51]⟩,
  ⟨(2436,2440),[9]⟩,
  ⟨(2515,2517),[27]⟩,
  ⟨(2519,2578),[48]⟩,
  ⟨(2541,2542),[39]⟩,
  ⟨(2668,2724),[26]⟩,
  ⟨(2681,2746),[55]⟩,
  ⟨(2684,2737),[45]⟩,
  ⟨(2689,2740),[47]⟩,
  ⟨(2690,2754),[21]⟩,
  ⟨(2698,2704),[12]⟩,
  ⟨(2699,2700),[54]⟩,
  ⟨(2704,2709),[32]⟩,
  ⟨(2705,2718),[42]⟩,
  ⟨(2707,2709),[20]⟩,
  ⟨(2716,2729),[37]⟩,
  ⟨(2719,2729),[28]⟩,
  ⟨(2734,2740),[24]⟩,
  ⟨(2736,2743),[52]⟩,
  ⟨(2737,2741),[10]⟩,
  ⟨(2740,2743),[38]⟩,
  ⟨(2740,2745),[49]⟩,
  ⟨(2744,2749),[35]⟩,
  ⟨(2837,2889),[25]⟩,
  ⟨(2839,2840),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1102
