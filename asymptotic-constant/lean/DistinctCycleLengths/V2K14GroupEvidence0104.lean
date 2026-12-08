module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R104
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 303), (243, 244), (302, 303), (338, 327), (314, 315), (253, 254), (253, 254), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1426,1431),[0, 1, 7]⟩,
  ⟨(1443,1450),[29]⟩,
  ⟨(1448,1453),[13, 44]⟩,
  ⟨(1546,1551),[3]⟩,
  ⟨(1563,1570),[15]⟩,
  ⟨(1570,1575),[6, 50]⟩,
  ⟨(1587,1594),[18, 40]⟩,
  ⟨(1740,1746),[5, 11, 43]⟩,
  ⟨(1758,1764),[16]⟩,
  ⟨(1762,1768),[8]⟩,
  ⟨(1780,1786),[31]⟩,
  ⟨(1860,1866),[2]⟩,
  ⟨(1878,1884),[36]⟩,
  ⟨(1884,1890),[56]⟩,
  ⟨(1902,1908),[19]⟩,
  ⟨(2366,2374),[9]⟩,
  ⟨(2368,2376),[4, 14, 46, 51]⟩,
  ⟨(2386,2390),[30]⟩,
  ⟨(2388,2392),[17, 23, 33, 41]⟩,
  ⟨(2390,2398),[48]⟩,
  ⟨(2410,2414),[27]⟩,
  ⟨(2488,2496),[53]⟩,
  ⟨(2508,2512),[22]⟩,
  ⟨(2532,2536),[39]⟩,
  ⟨(2680,2689),[12, 45]⟩,
  ⟨(2682,2691),[10, 47, 49, 54, 55]⟩,
  ⟨(2701,2704),[24, 35]⟩,
  ⟨(2703,2706),[20, 21, 26, 28, 32, 37, 38]⟩,
  ⟨(2725,2728),[25, 34]⟩,
  ⟨(2802,2811),[52]⟩,
  ⟨(2823,2826),[42]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R104
