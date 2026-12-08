module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1317
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 246), (245, 246), (245, 246), (316, 294), (318, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (297, 318), (297, 318), (317, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1460),[15, 29]⟩,
  ⟨(1441,1446),[0, 7]⟩,
  ⟨(1442,1446),[1, 3]⟩,
  ⟨(1545,1590),[6, 13]⟩,
  ⟨(1565,1566),[18, 40]⟩,
  ⟨(1585,1590),[44, 50]⟩,
  ⟨(1718,1764),[5]⟩,
  ⟨(1740,1777),[16, 36]⟩,
  ⟨(1758,1764),[43]⟩,
  ⟨(1759,1764),[2, 11]⟩,
  ⟨(1862,1908),[56]⟩,
  ⟨(1882,1884),[19, 31]⟩,
  ⟨(1902,1908),[8]⟩,
  ⟨(2352,2400),[14]⟩,
  ⟨(2371,2376),[22, 41]⟩,
  ⟨(2372,2376),[17, 33]⟩,
  ⟨(2376,2411),[23, 30]⟩,
  ⟨(2392,2400),[51]⟩,
  ⟨(2393,2400),[4, 9, 46, 53]⟩,
  ⟨(2496,2544),[48]⟩,
  ⟨(2516,2520),[27, 39]⟩,
  ⟨(2669,2718),[49, 55]⟩,
  ⟨(2688,2694),[21, 28, 35, 42]⟩,
  ⟨(2689,2694),[20, 26, 32, 38]⟩,
  ⟨(2694,2728),[24, 37]⟩,
  ⟨(2710,2718),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2833,2838),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1317
