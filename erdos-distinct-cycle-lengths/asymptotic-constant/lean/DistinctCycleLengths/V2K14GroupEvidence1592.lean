module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1592
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 247), (309, 311), (314, 317), (250, 251), (256, 254), (314, 317), (315, 317), (313, 318), (315, 314), (318, 318), (318, 316), (319, 322), (317, 320), (314, 315), (320, 323)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1436,1444),[29]⟩,
  ⟨(1439,1444),[1]⟩,
  ⟨(1440,1449),[15]⟩,
  ⟨(1447,1452),[3]⟩,
  ⟨(1458,1459),[18]⟩,
  ⟨(1460,1465),[40]⟩,
  ⟨(1571,1581),[7]⟩,
  ⟨(1571,1586),[0]⟩,
  ⟨(1579,1590),[6]⟩,
  ⟨(1579,1591),[13]⟩,
  ⟨(1583,1588),[50]⟩,
  ⟨(1585,1591),[44]⟩,
  ⟨(1757,1765),[16]⟩,
  ⟨(1760,1771),[11]⟩,
  ⟨(1761,1769),[36]⟩,
  ⟨(1762,1774),[2]⟩,
  ⟨(1767,1772),[31]⟩,
  ⟨(1769,1773),[19]⟩,
  ⟨(1884,1894),[5]⟩,
  ⟨(1886,1897),[43]⟩,
  ⟨(1896,1911),[8]⟩,
  ⟨(1906,1914),[56]⟩,
  ⟨(2383,2396),[23]⟩,
  ⟨(2387,2401),[41]⟩,
  ⟨(2389,2399),[17]⟩,
  ⟨(2389,2408),[30]⟩,
  ⟨(2390,2404),[4]⟩,
  ⟨(2392,2403),[9]⟩,
  ⟨(2393,2402),[33]⟩,
  ⟨(2393,2403),[22]⟩,
  ⟨(2394,2401),[46]⟩,
  ⟨(2400,2412),[53]⟩,
  ⟨(2405,2415),[39]⟩,
  ⟨(2409,2420),[27]⟩,
  ⟨(2520,2543),[14]⟩,
  ⟨(2524,2535),[48]⟩,
  ⟨(2528,2538),[51]⟩,
  ⟨(2696,2709),[21]⟩,
  ⟨(2702,2716),[35]⟩,
  ⟨(2704,2721),[37]⟩,
  ⟨(2705,2715),[47]⟩,
  ⟨(2705,2721),[10]⟩,
  ⟨(2706,2722),[28]⟩,
  ⟨(2707,2719),[45]⟩,
  ⟨(2708,2724),[32]⟩,
  ⟨(2710,2719),[38]⟩,
  ⟨(2710,2724),[24]⟩,
  ⟨(2710,2726),[26]⟩,
  ⟨(2710,2731),[42]⟩,
  ⟨(2713,2735),[12]⟩,
  ⟨(2714,2723),[20]⟩,
  ⟨(2714,2724),[25]⟩,
  ⟨(2717,2728),[54]⟩,
  ⟨(2718,2732),[34]⟩,
  ⟨(2719,2726),[52]⟩,
  ⟨(2837,2854),[55]⟩,
  ⟨(2839,2851),[49]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1592
