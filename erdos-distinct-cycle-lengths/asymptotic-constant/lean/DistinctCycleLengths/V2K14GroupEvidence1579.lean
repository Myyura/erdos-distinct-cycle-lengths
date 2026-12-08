module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1579
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(244, 244), (243, 246), (243, 244), (318, 318), (315, 317), (317, 319), (320, 320), (298, 300), (327, 325), (321, 321), (316, 319), (313, 316), (316, 318), (317, 319), (319, 316)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1419,1425),[15]⟩,
  ⟨(1423,1426),[0]⟩,
  ⟨(1439,1446),[1]⟩,
  ⟨(1443,1448),[29]⟩,
  ⟨(1443,1450),[7]⟩,
  ⟨(1445,1448),[3]⟩,
  ⟨(1575,1581),[50]⟩,
  ⟨(1577,1578),[6]⟩,
  ⟨(1583,1590),[40]⟩,
  ⟨(1583,1592),[13]⟩,
  ⟨(1585,1589),[18]⟩,
  ⟨(1593,1595),[44]⟩,
  ⟨(1736,1740),[2]⟩,
  ⟨(1738,1749),[43]⟩,
  ⟨(1748,1760),[11]⟩,
  ⟨(1760,1763),[16]⟩,
  ⟨(1766,1768),[36]⟩,
  ⟨(1766,1772),[5]⟩,
  ⟨(1890,1897),[19]⟩,
  ⟨(1894,1896),[8]⟩,
  ⟨(1902,1909),[56]⟩,
  ⟨(1908,1914),[31]⟩,
  ⟨(2366,2378),[14]⟩,
  ⟨(2366,2379),[53]⟩,
  ⟨(2370,2383),[17]⟩,
  ⟨(2376,2387),[23]⟩,
  ⟨(2380,2382),[30]⟩,
  ⟨(2382,2386),[4]⟩,
  ⟨(2392,2401),[46]⟩,
  ⟨(2392,2402),[41]⟩,
  ⟨(2396,2404),[9]⟩,
  ⟨(2400,2403),[22]⟩,
  ⟨(2400,2408),[33]⟩,
  ⟨(2402,2407),[51]⟩,
  ⟨(2528,2532),[39]⟩,
  ⟨(2532,2541),[48]⟩,
  ⟨(2534,2543),[27]⟩,
  ⟨(2679,2697),[26]⟩,
  ⟨(2685,2694),[12]⟩,
  ⟨(2687,2703),[55]⟩,
  ⟨(2689,2696),[42]⟩,
  ⟨(2691,2700),[32]⟩,
  ⟨(2691,2703),[45]⟩,
  ⟨(2693,2702),[10]⟩,
  ⟨(2697,2709),[47]⟩,
  ⟨(2699,2709),[21]⟩,
  ⟨(2703,2706),[37]⟩,
  ⟨(2703,2715),[28]⟩,
  ⟨(2707,2717),[54]⟩,
  ⟨(2715,2721),[52]⟩,
  ⟨(2717,2721),[24]⟩,
  ⟨(2717,2723),[20]⟩,
  ⟨(2717,2726),[38]⟩,
  ⟨(2719,2727),[49]⟩,
  ⟨(2723,2728),[35]⟩,
  ⟨(2841,2853),[25]⟩,
  ⟨(2851,2854),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1579
