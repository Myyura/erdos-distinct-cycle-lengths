module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R952
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(340, 336), (290, 292), (342, 344), (323, 320), (313, 312), (278, 280), (317, 320), (263, 264), (303, 304), (295, 296), (286, 288), (325, 328)]
def word : Nat → Nat := fun i => (masks0_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1194),[19]⟩,
  ⟨(1208,1216),[23]⟩,
  ⟨(1228,1229),[1]⟩,
  ⟨(1235,1244),[0]⟩,
  ⟨(1425,1432),[27]⟩,
  ⟨(1501,1512),[6]⟩,
  ⟨(1503,1504),[9]⟩,
  ⟨(1530,1540),[5]⟩,
  ⟨(1532,1534),[7]⟩,
  ⟨(1584,1585),[15]⟩,
  ⟨(1607,1608),[3]⟩,
  ⟨(1632,1633),[8]⟩,
  ⟨(1793,1804),[22]⟩,
  ⟨(1796,1797),[20]⟩,
  ⟨(1876,1880),[12]⟩,
  ⟨(1884,1888),[2]⟩,
  ⟨(2082,2084),[25]⟩,
  ⟨(2104,2116),[28]⟩,
  ⟨(2105,2112),[18]⟩,
  ⟨(2134,2140),[17]⟩,
  ⟨(2136,2140),[16]⟩,
  ⟨(2158,2164),[4]⟩,
  ⟨(2181,2184),[26]⟩,
  ⟨(2182,2188),[10]⟩,
  ⟨(2442,2448),[24]⟩,
  ⟨(2452,2456),[21]⟩,
  ⟨(2461,2468),[11]⟩,
  ⟨(2479,2484),[14]⟩,
  ⟨(2484,2488),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R952
