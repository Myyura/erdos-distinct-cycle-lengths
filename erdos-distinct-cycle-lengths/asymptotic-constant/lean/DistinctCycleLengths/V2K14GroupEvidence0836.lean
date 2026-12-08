module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R836
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 314), (273, 272), (367, 366), (356, 356), (256, 256), (323, 322), (238, 238), (342, 342), (341, 340), (253, 253), (334, 334), (277, 276)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1173,1174),[26]⟩,
  ⟨(1176,1178),[1]⟩,
  ⟨(1213,1216),[3]⟩,
  ⟨(1228,1230),[8]⟩,
  ⟨(1423,1425),[6]⟩,
  ⟨(1450,1453),[0]⟩,
  ⟨(1486,1489),[2]⟩,
  ⟨(1606,1609),[14]⟩,
  ⟨(1610,1611),[16]⟩,
  ⟨(1614,1617),[7, 25]⟩,
  ⟨(1631,1633),[18]⟩,
  ⟨(1721,1722),[19]⟩,
  ⟨(1845,1848),[5]⟩,
  ⟨(1880,1884),[22]⟩,
  ⟨(1892,1896),[10]⟩,
  ⟨(1931,1935),[4]⟩,
  ⟨(2095,2099),[11]⟩,
  ⟨(2099,2101),[12]⟩,
  ⟨(2122,2127),[23]⟩,
  ⟨(2147,2151),[27]⟩,
  ⟨(2162,2165),[9]⟩,
  ⟨(2179,2181),[20]⟩,
  ⟨(2183,2187),[28]⟩,
  ⟨(2385,2388),[21]⟩,
  ⟨(2428,2432),[15]⟩,
  ⟨(2512,2516),[24]⟩,
  ⟨(2548,2552),[17]⟩,
  ⟨(2561,2566),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R836
