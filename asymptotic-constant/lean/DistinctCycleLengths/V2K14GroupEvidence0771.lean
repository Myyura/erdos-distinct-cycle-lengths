module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R771
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(232, 233), (283, 284), (323, 323), (335, 335), (256, 256), (323, 323), (291, 292), (263, 263), (299, 300), (283, 284), (331, 331), (336, 336)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1148),[0]⟩,
  ⟨(1181,1183),[1, 7, 26]⟩,
  ⟨(1208,1209),[16]⟩,
  ⟨(1212,1214),[3]⟩,
  ⟨(1656,1659),[21, 25]⟩,
  ⟨(1692,1696),[9]⟩,
  ⟨(1713,1716),[4]⟩,
  ⟨(1727,1730),[14, 17]⟩,
  ⟨(1764,1766),[18]⟩,
  ⟨(1774,1777),[19]⟩,
  ⟨(1807,1808),[23]⟩,
  ⟨(1816,1819),[8]⟩,
  ⟨(1827,1829),[5, 22]⟩,
  ⟨(1863,1866),[10, 13]⟩,
  ⟨(1864,1865),[2, 6]⟩,
  ⟨(2275,2279),[20]⟩,
  ⟨(2338,2342),[12]⟩,
  ⟨(2373,2376),[27]⟩,
  ⟨(2382,2387),[11]⟩,
  ⟨(2410,2412),[15]⟩,
  ⟨(2442,2444),[24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R771
