module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R255
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 263), (308, 263), (248, 248), (317, 318), (317, 318), (317, 318), (317, 318), (252, 302), (247, 292), (312, 311), (317, 318), (317, 318), (317, 318), (317, 318), (315, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1437,1439),[3, 7]⟩,
  ⟨(1440,1446),[0]⟩,
  ⟨(1442,1449),[15]⟩,
  ⟨(1445,1541),[50]⟩,
  ⟨(1448,1545),[6]⟩,
  ⟨(1473,1562),[29]⟩,
  ⟨(1480,1567),[1]⟩,
  ⟨(1578,1580),[44]⟩,
  ⟨(1580,1583),[40]⟩,
  ⟨(1583,1587),[18]⟩,
  ⟨(1585,1590),[13]⟩,
  ⟨(1749,1750),[36]⟩,
  ⟨(1754,1757),[5]⟩,
  ⟨(1754,1760),[43]⟩,
  ⟨(1757,1764),[2]⟩,
  ⟨(1765,1863),[8]⟩,
  ⟨(1767,1866),[19]⟩,
  ⟨(1795,1882),[16]⟩,
  ⟨(1798,1884),[11]⟩,
  ⟨(1895,1898),[56]⟩,
  ⟨(1897,1901),[31]⟩,
  ⟨(2381,2383),[51]⟩,
  ⟨(2381,2389),[4]⟩,
  ⟨(2383,2386),[33]⟩,
  ⟨(2383,2392),[23]⟩,
  ⟨(2386,2390),[22]⟩,
  ⟨(2386,2393),[30]⟩,
  ⟨(2388,2393),[9]⟩,
  ⟨(2388,2396),[53]⟩,
  ⟨(2391,2400),[14]⟩,
  ⟨(2393,2403),[17]⟩,
  ⟨(2394,2492),[39]⟩,
  ⟨(2396,2495),[48]⟩,
  ⟨(2424,2511),[46]⟩,
  ⟨(2427,2513),[41]⟩,
  ⟨(2534,2541),[27]⟩,
  ⟨(2693,2700),[37]⟩,
  ⟨(2695,2703),[47]⟩,
  ⟨(2698,2701),[49, 52]⟩,
  ⟨(2698,2707),[10]⟩,
  ⟨(2700,2704),[35, 38]⟩,
  ⟨(2700,2710),[21]⟩,
  ⟨(2703,2708),[20, 24]⟩,
  ⟨(2703,2711),[32, 42]⟩,
  ⟨(2705,2714),[45, 55]⟩,
  ⟨(2708,2718),[12]⟩,
  ⟨(2710,2721),[26]⟩,
  ⟨(2711,2810),[34]⟩,
  ⟨(2718,2820),[25]⟩,
  ⟨(2742,2828),[54]⟩,
  ⟨(2749,2833),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R255
