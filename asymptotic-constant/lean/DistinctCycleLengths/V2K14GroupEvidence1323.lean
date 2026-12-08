module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1323
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(247, 248), (247, 248), (247, 248), (317, 318), (317, 318), (317, 318), (317, 318), (315, 318), (308, 307), (311, 311), (317, 318), (317, 318), (317, 318), (317, 318), (315, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1436,1439),[3, 7]⟩,
  ⟨(1439,1443),[29]⟩,
  ⟨(1441,1447),[0]⟩,
  ⟨(1443,1450),[15]⟩,
  ⟨(1445,1450),[1]⟩,
  ⟨(1568,1572),[50]⟩,
  ⟨(1572,1576),[6]⟩,
  ⟨(1577,1580),[44]⟩,
  ⟨(1579,1583),[40]⟩,
  ⟨(1583,1587),[18]⟩,
  ⟨(1585,1590),[13]⟩,
  ⟨(1747,1750),[36]⟩,
  ⟨(1753,1757),[5]⟩,
  ⟨(1754,1761),[43]⟩,
  ⟨(1758,1765),[2]⟩,
  ⟨(1760,1765),[16]⟩,
  ⟨(1762,1768),[11]⟩,
  ⟨(1889,1894),[8]⟩,
  ⟨(1891,1897),[19]⟩,
  ⟨(1894,1898),[56]⟩,
  ⟨(1896,1901),[31]⟩,
  ⟨(2379,2383),[51]⟩,
  ⟨(2381,2386),[33]⟩,
  ⟨(2383,2390),[4]⟩,
  ⟨(2385,2390),[22]⟩,
  ⟨(2385,2393),[23]⟩,
  ⟨(2386,2394),[30]⟩,
  ⟨(2387,2393),[9]⟩,
  ⟨(2388,2394),[46]⟩,
  ⟨(2388,2397),[53]⟩,
  ⟨(2390,2397),[41]⟩,
  ⟨(2392,2401),[14]⟩,
  ⟨(2394,2404),[17]⟩,
  ⟨(2517,2523),[39]⟩,
  ⟨(2519,2526),[48]⟩,
  ⟨(2534,2541),[27]⟩,
  ⟨(2694,2701),[37]⟩,
  ⟨(2696,2701),[49, 52]⟩,
  ⟨(2696,2704),[47]⟩,
  ⟨(2698,2704),[35, 38]⟩,
  ⟨(2700,2708),[10]⟩,
  ⟨(2702,2708),[20, 24]⟩,
  ⟨(2702,2711),[21]⟩,
  ⟨(2703,2712),[32, 42]⟩,
  ⟨(2705,2712),[54]⟩,
  ⟨(2705,2715),[45, 55]⟩,
  ⟨(2709,2719),[12]⟩,
  ⟨(2711,2719),[28]⟩,
  ⟨(2711,2722),[26]⟩,
  ⟨(2834,2841),[34]⟩,
  ⟨(2842,2851),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1323
