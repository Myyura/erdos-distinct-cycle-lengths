module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1591
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 246), (243, 260), (242, 260), (317, 306), (316, 301), (315, 319), (313, 321), (317, 321), (319, 320), (316, 318), (316, 318), (313, 321), (316, 317), (312, 319), (313, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1426,1447),[1]⟩,
  ⟨(1428,1480),[0]⟩,
  ⟨(1432,1480),[7]⟩,
  ⟨(1433,1449),[29]⟩,
  ⟨(1434,1451),[15]⟩,
  ⟨(1435,1444),[3]⟩,
  ⟨(1562,1574),[18]⟩,
  ⟨(1563,1578),[40]⟩,
  ⟨(1569,1597),[13]⟩,
  ⟨(1573,1594),[44]⟩,
  ⟨(1577,1595),[6]⟩,
  ⟨(1581,1598),[50]⟩,
  ⟨(1742,1765),[2]⟩,
  ⟨(1744,1769),[16]⟩,
  ⟨(1745,1764),[11]⟩,
  ⟨(1745,1797),[5]⟩,
  ⟨(1749,1771),[36]⟩,
  ⟨(1749,1796),[43]⟩,
  ⟨(1883,1901),[19]⟩,
  ⟨(1884,1889),[31]⟩,
  ⟨(1886,1911),[56]⟩,
  ⟨(1890,1920),[8]⟩,
  ⟨(2371,2435),[14]⟩,
  ⟨(2372,2407),[9]⟩,
  ⟨(2372,2408),[41]⟩,
  ⟨(2373,2399),[46]⟩,
  ⟨(2375,2409),[30]⟩,
  ⟨(2375,2436),[51]⟩,
  ⟨(2376,2406),[17]⟩,
  ⟨(2377,2404),[22]⟩,
  ⟨(2378,2402),[53]⟩,
  ⟨(2379,2404),[4]⟩,
  ⟨(2382,2411),[23]⟩,
  ⟨(2384,2401),[33]⟩,
  ⟨(2519,2521),[27]⟩,
  ⟨(2523,2524),[39]⟩,
  ⟨(2524,2553),[48]⟩,
  ⟨(2687,2724),[12, 28]⟩,
  ⟨(2688,2720),[54]⟩,
  ⟨(2688,2726),[42]⟩,
  ⟨(2688,2755),[55]⟩,
  ⟨(2689,2721),[52]⟩,
  ⟨(2689,2723),[45]⟩,
  ⟨(2690,2725),[10]⟩,
  ⟨(2690,2729),[24]⟩,
  ⟨(2691,2722),[32]⟩,
  ⟨(2691,2726),[38]⟩,
  ⟨(2692,2726),[35]⟩,
  ⟨(2692,2749),[49]⟩,
  ⟨(2693,2731),[37]⟩,
  ⟨(2695,2721),[20]⟩,
  ⟨(2695,2723),[26]⟩,
  ⟨(2695,2728),[21]⟩,
  ⟨(2700,2720),[47]⟩,
  ⟨(2838,2846),[25]⟩,
  ⟨(2841,2842),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1591
