module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1166
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (311, 302), (311, 302), (301, 302), (301, 302), (325, 326), (301, 302), (311, 312), (301, 302)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1505,1510),[29, 44]⟩,
  ⟨(1510,1515),[0, 3, 15]⟩,
  ⟨(1515,1520),[1, 18]⟩,
  ⟨(1520,1535),[6]⟩,
  ⟨(1529,1534),[40]⟩,
  ⟨(1534,1539),[7]⟩,
  ⟨(1534,1549),[50]⟩,
  ⟨(1539,1544),[13]⟩,
  ⟨(1806,1812),[16]⟩,
  ⟨(1812,1816),[43]⟩,
  ⟨(1812,1826),[19]⟩,
  ⟨(1816,1822),[31]⟩,
  ⟨(1822,1826),[2, 5]⟩,
  ⟨(1830,1836),[11]⟩,
  ⟨(1836,1840),[36]⟩,
  ⟨(1836,1850),[8]⟩,
  ⟨(1840,1846),[56]⟩,
  ⟨(2416,2418),[30, 33]⟩,
  ⟨(2416,2428),[4]⟩,
  ⟨(2418,2426),[46]⟩,
  ⟨(2426,2428),[17, 22]⟩,
  ⟨(2426,2438),[48]⟩,
  ⟨(2432,2440),[27]⟩,
  ⟨(2440,2442),[51, 53]⟩,
  ⟨(2440,2452),[23]⟩,
  ⟨(2442,2450),[41]⟩,
  ⟨(2450,2452),[9, 14]⟩,
  ⟨(2450,2462),[39]⟩,
  ⟨(2718,2719),[20]⟩,
  ⟨(2718,2729),[34, 47]⟩,
  ⟨(2728,2729),[32, 35, 45, 49]⟩,
  ⟨(2728,2739),[21]⟩,
  ⟨(2733,2742),[54]⟩,
  ⟨(2742,2743),[12, 24, 26]⟩,
  ⟨(2742,2753),[37]⟩,
  ⟨(2743,2752),[28]⟩,
  ⟨(2752,2753),[38, 42, 52, 55]⟩,
  ⟨(2752,2763),[10, 25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1166
