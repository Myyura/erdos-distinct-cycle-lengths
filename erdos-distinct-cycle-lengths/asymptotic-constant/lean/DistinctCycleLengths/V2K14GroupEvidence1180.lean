module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1180
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(352, 341), (340, 353), (352, 353), (292, 293), (304, 293), (304, 293), (292, 293), (316, 293), (292, 293), (292, 293), (268, 269), (292, 281), (292, 293), (268, 293), (268, 305)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1400,1453),[18]⟩,
  ⟨(1424,1453),[44]⟩,
  ⟨(1429,1460),[50]⟩,
  ⟨(1436,1477),[6]⟩,
  ⟨(1448,1453),[13]⟩,
  ⟨(1453,1472),[40]⟩,
  ⟨(1549,1580),[15]⟩,
  ⟨(1556,1573),[1]⟩,
  ⟨(1568,1597),[0]⟩,
  ⟨(1573,1580),[7, 29]⟩,
  ⟨(1573,1592),[3]⟩,
  ⟨(1680,1734),[56]⟩,
  ⟨(1734,1764),[19]⟩,
  ⟨(1752,1758),[31]⟩,
  ⟨(1758,1764),[8]⟩,
  ⟨(1812,1854),[16]⟩,
  ⟨(1836,1878),[5]⟩,
  ⟨(1854,1872),[36, 43]⟩,
  ⟨(1854,1884),[11]⟩,
  ⟨(1860,1878),[2]⟩,
  ⟨(2312,2320),[27]⟩,
  ⟨(2320,2324),[48]⟩,
  ⟨(2324,2344),[39]⟩,
  ⟨(2384,2440),[22]⟩,
  ⟨(2396,2440),[46, 51]⟩,
  ⟨(2416,2456),[23]⟩,
  ⟨(2416,2468),[53]⟩,
  ⟨(2420,2440),[41]⟩,
  ⟨(2432,2440),[17]⟩,
  ⟨(2432,2464),[14]⟩,
  ⟨(2440,2456),[9]⟩,
  ⟨(2456,2464),[4]⟩,
  ⟨(2464,2468),[30, 33]⟩,
  ⟨(2601,2628),[25]⟩,
  ⟨(2649,2652),[34]⟩,
  ⟨(2676,2721),[28]⟩,
  ⟨(2676,2745),[49]⟩,
  ⟨(2688,2721),[52]⟩,
  ⟨(2700,2721),[54]⟩,
  ⟨(2700,2745),[20]⟩,
  ⟨(2712,2721),[21, 24, 55]⟩,
  ⟨(2721,2748),[45]⟩,
  ⟨(2721,2760),[26, 47]⟩,
  ⟨(2724,2745),[38, 42]⟩,
  ⟨(2736,2745),[10, 35, 37]⟩,
  ⟨(2736,2769),[32]⟩,
  ⟨(2745,2772),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1180
