module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R612
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(244, 245), (248, 264), (248, 264), (349, 331), (314, 298), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1440,1443),[1, 3]⟩,
  ⟨(1447,1482),[0, 7]⟩,
  ⟨(1475,1476),[15, 29]⟩,
  ⟨(1583,1614),[18, 40]⟩,
  ⟨(1585,1590),[6, 13, 44, 50]⟩,
  ⟨(1757,1761),[2, 11]⟩,
  ⟨(1764,1800),[5, 43]⟩,
  ⟨(1792,1794),[16, 36]⟩,
  ⟨(1901,1931),[19, 31]⟩,
  ⟨(1902,1908),[8, 56]⟩,
  ⟨(2391,2397),[4, 9, 46, 53]⟩,
  ⟨(2398,2436),[14, 51]⟩,
  ⟨(2426,2430),[22, 23, 30, 41]⟩,
  ⟨(2427,2429),[17, 33]⟩,
  ⟨(2536,2544),[48]⟩,
  ⟨(2537,2565),[27, 39]⟩,
  ⟨(2708,2715),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2715,2754),[49, 55]⟩,
  ⟨(2743,2748),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2744,2747),[20, 26, 32, 38]⟩,
  ⟨(2855,2882),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R612
