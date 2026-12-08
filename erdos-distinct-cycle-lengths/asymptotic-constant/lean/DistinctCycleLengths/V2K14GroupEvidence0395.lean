module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R395
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 295), (306, 310), (286, 282), (288, 288), (238, 239), (299, 302), (363, 361), (278, 279), (333, 335), (259, 262), (318, 314), (357, 359)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1150,1156),[3]⟩,
  ⟨(1155,1158),[1]⟩,
  ⟨(1216,1221),[8]⟩,
  ⟨(1233,1237),[26]⟩,
  ⟨(1404,1406),[18]⟩,
  ⟨(1421,1422),[16]⟩,
  ⟨(1464,1474),[14]⟩,
  ⟨(1536,1537),[0]⟩,
  ⟨(1561,1563),[7]⟩,
  ⟨(1585,1589),[25]⟩,
  ⟨(1596,1598),[6]⟩,
  ⟨(1626,1630),[2]⟩,
  ⟨(1693,1694),[5]⟩,
  ⟨(1783,1788),[19]⟩,
  ⟨(1865,1869),[22]⟩,
  ⟨(1895,1901),[10]⟩,
  ⟨(1973,1974),[20]⟩,
  ⟨(2044,2051),[27]⟩,
  ⟨(2098,2101),[12]⟩,
  ⟨(2104,2119),[23]⟩,
  ⟨(2115,2128),[4]⟩,
  ⟨(2129,2132),[9]⟩,
  ⟨(2137,2141),[28]⟩,
  ⟨(2141,2153),[11]⟩,
  ⟨(2407,2408),[24]⟩,
  ⟨(2415,2420),[15]⟩,
  ⟨(2433,2437),[13]⟩,
  ⟨(2462,2468),[21]⟩,
  ⟨(2480,2482),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R395
