module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R770
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 301), (313, 315), (313, 315), (313, 315), (313, 315), (313, 315), (313, 315), (306, 301), (313, 315), (306, 301), (323, 328), (317, 312)]
def word : Nat → Nat := fun i => (masks0_62[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1232,1238),[15, 26]⟩,
  ⟨(1243,1249),[0]⟩,
  ⟨(1256,1259),[6]⟩,
  ⟨(1558,1561),[3, 7, 22]⟩,
  ⟨(1568,1574),[1, 13, 17]⟩,
  ⟨(1569,1572),[8]⟩,
  ⟨(1579,1585),[2]⟩,
  ⟨(1862,1864),[11]⟩,
  ⟨(1873,1875),[16]⟩,
  ⟨(1874,1875),[5]⟩,
  ⟨(1885,1886),[25]⟩,
  ⟨(2163,2170),[19]⟩,
  ⟨(2174,2181),[4, 20, 23]⟩,
  ⟨(2176,2180),[27]⟩,
  ⟨(2187,2191),[14, 18, 28]⟩,
  ⟨(2500,2505),[21, 24]⟩,
  ⟨(2501,2503),[12]⟩,
  ⟨(2511,2516),[10]⟩,
  ⟨(2514,2533),[9]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R770
