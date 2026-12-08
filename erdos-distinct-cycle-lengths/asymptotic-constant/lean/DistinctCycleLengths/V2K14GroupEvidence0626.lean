module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R626
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 319), (277, 277), (303, 303), (293, 293), (302, 303), (335, 336), (243, 244), (357, 357), (340, 341), (298, 299), (336, 337), (259, 259)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1196),[8]⟩,
  ⟨(1213,1215),[3]⟩,
  ⟨(1233,1236),[1]⟩,
  ⟨(1238,1241),[26]⟩,
  ⟨(1418,1420),[2]⟩,
  ⟨(1425,1428),[0]⟩,
  ⟨(1471,1475),[6]⟩,
  ⟨(1497,1500),[7]⟩,
  ⟨(1569,1571),[18]⟩,
  ⟨(1580,1582),[14]⟩,
  ⟨(1623,1626),[16]⟩,
  ⟨(1627,1630),[25]⟩,
  ⟨(1752,1755),[19]⟩,
  ⟨(1823,1826),[10]⟩,
  ⟨(1855,1858),[22]⟩,
  ⟨(1892,1897),[5]⟩,
  ⟨(2032,2037),[4]⟩,
  ⟨(2094,2098),[9]⟩,
  ⟨(2104,2109),[11]⟩,
  ⟨(2147,2153),[12]⟩,
  ⟨(2166,2169),[20]⟩,
  ⟨(2170,2173),[28]⟩,
  ⟨(2177,2181),[27]⟩,
  ⟨(2188,2192),[23]⟩,
  ⟨(2369,2372),[15]⟩,
  ⟨(2381,2385),[21]⟩,
  ⟨(2444,2448),[17]⟩,
  ⟨(2482,2487),[13]⟩,
  ⟨(2534,2540),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R626
