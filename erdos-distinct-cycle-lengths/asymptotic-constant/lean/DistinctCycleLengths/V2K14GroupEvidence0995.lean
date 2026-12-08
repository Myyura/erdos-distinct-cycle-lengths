module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R995
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(352, 353), (264, 353), (264, 365), (380, 305), (368, 293), (292, 293), (292, 281), (292, 269), (292, 293), (292, 305), (292, 293), (292, 293), (292, 293), (292, 269), (292, 281)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1404,1549),[0]⟩,
  ⟨(1404,1597),[7]⟩,
  ⟨(1405,1460),[6]⟩,
  ⟨(1429,1460),[13]⟩,
  ⟨(1441,1624),[18]⟩,
  ⟨(1453,1460),[44, 50]⟩,
  ⟨(1489,1624),[40]⟩,
  ⟨(1549,1568),[1]⟩,
  ⟨(1568,1597),[3]⟩,
  ⟨(1580,1585),[15]⟩,
  ⟨(1580,1609),[29]⟩,
  ⟨(1696,1854),[5]⟩,
  ⟨(1696,1878),[43]⟩,
  ⟨(1710,1752),[8]⟩,
  ⟨(1734,1752),[56]⟩,
  ⟨(1746,1916),[19, 31]⟩,
  ⟨(1830,1860),[2]⟩,
  ⟨(1860,1878),[11]⟩,
  ⟨(1866,1872),[16]⟩,
  ⟨(1872,1914),[36]⟩,
  ⟨(2280,2416),[14]⟩,
  ⟨(2280,2464),[51]⟩,
  ⟨(2296,2336),[48]⟩,
  ⟨(2308,2500),[39]⟩,
  ⟨(2332,2500),[27]⟩,
  ⟨(2416,2444),[4]⟩,
  ⟨(2428,2444),[17]⟩,
  ⟨(2440,2444),[9, 46]⟩,
  ⟨(2444,2464),[53]⟩,
  ⟨(2444,2500),[33]⟩,
  ⟨(2452,2456),[22, 23, 30, 41]⟩,
  ⟨(2572,2721),[55]⟩,
  ⟨(2572,2745),[49]⟩,
  ⟨(2589,2792),[25]⟩,
  ⟨(2613,2792),[34]⟩,
  ⟨(2697,2736),[10]⟩,
  ⟨(2709,2748),[21]⟩,
  ⟨(2721,2736),[12, 45]⟩,
  ⟨(2733,2736),[32]⟩,
  ⟨(2733,2748),[28, 37, 42]⟩,
  ⟨(2736,2745),[47, 52, 54]⟩,
  ⟨(2736,2757),[20, 26, 38]⟩,
  ⟨(2748,2757),[24, 35]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R995
