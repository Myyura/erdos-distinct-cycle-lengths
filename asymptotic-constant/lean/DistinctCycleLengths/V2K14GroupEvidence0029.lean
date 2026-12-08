module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R29
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(243, 244), (243, 244), (243, 244), (327, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1431,1436),[0, 1, 3, 7]⟩,
  ⟨(1436,1443),[15, 29]⟩,
  ⟨(1575,1580),[6, 13, 44, 50]⟩,
  ⟨(1580,1587),[18, 40]⟩,
  ⟨(1746,1752),[2, 5, 11, 43]⟩,
  ⟨(1752,1758),[16, 36]⟩,
  ⟨(1890,1896),[8, 56]⟩,
  ⟨(1896,1902),[19, 31]⟩,
  ⟨(2376,2384),[4, 9, 14, 46, 51, 53]⟩,
  ⟨(2384,2388),[17, 22, 23, 30, 33, 41]⟩,
  ⟨(2520,2528),[48]⟩,
  ⟨(2528,2532),[27, 39]⟩,
  ⟨(2691,2700),[10, 12, 45, 47, 49, 52, 54, 55]⟩,
  ⟨(2700,2703),[20, 21, 24, 26, 28, 32, 35, 37, 38, 42]⟩,
  ⟨(2844,2847),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R29
