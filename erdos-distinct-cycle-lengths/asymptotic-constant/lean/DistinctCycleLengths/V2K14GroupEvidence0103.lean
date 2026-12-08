module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R103
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(241, 243), (241, 302), (241, 302), (349, 277), (313, 253), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1421,1426),[1, 3]⟩,
  ⟨(1421,1546),[0, 7]⟩,
  ⟨(1450,1457),[15, 29]⟩,
  ⟨(1472,1601),[18, 40]⟩,
  ⟨(1565,1570),[6, 13, 44, 50]⟩,
  ⟨(1734,1740),[2, 11]⟩,
  ⟨(1734,1860),[5, 43]⟩,
  ⟨(1764,1770),[16, 36]⟩,
  ⟨(1786,1914),[19, 31]⟩,
  ⟨(1878,1884),[8, 56]⟩,
  ⟨(2360,2368),[4, 9, 46, 53]⟩,
  ⟨(2360,2488),[14, 51]⟩,
  ⟨(2390,2396),[17, 33]⟩,
  ⟨(2392,2396),[22, 23, 30, 41]⟩,
  ⟨(2414,2540),[27, 39]⟩,
  ⟨(2504,2512),[48]⟩,
  ⟨(2673,2682),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2673,2802),[49, 55]⟩,
  ⟨(2704,2709),[20, 26, 32, 38]⟩,
  ⟨(2706,2709),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2728,2853),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R103
