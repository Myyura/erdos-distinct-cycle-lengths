module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R408
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 278), (304, 304), (296, 296), (331, 330), (291, 290), (357, 354), (340, 344), (332, 328), (279, 278), (276, 272), (318, 316), (336, 340)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1190),[1]⟩,
  ⟨(1222,1227),[26]⟩,
  ⟨(1226,1233),[3]⟩,
  ⟨(1237,1238),[8]⟩,
  ⟨(1504,1512),[18]⟩,
  ⟨(1523,1526),[7]⟩,
  ⟨(1540,1548),[0]⟩,
  ⟨(1594,1600),[2]⟩,
  ⟨(1594,1601),[14]⟩,
  ⟨(1616,1622),[25]⟩,
  ⟨(1618,1629),[16]⟩,
  ⟨(1626,1627),[6]⟩,
  ⟨(1806,1815),[5]⟩,
  ⟨(1845,1846),[10]⟩,
  ⟨(1904,1906),[19]⟩,
  ⟨(1904,1908),[22]⟩,
  ⟨(2082,2087),[27]⟩,
  ⟨(2134,2141),[28]⟩,
  ⟨(2136,2148),[20]⟩,
  ⟨(2158,2159),[9]⟩,
  ⟨(2160,2164),[11]⟩,
  ⟨(2172,2176),[23]⟩,
  ⟨(2181,2182),[4]⟩,
  ⟨(2184,2192),[12]⟩,
  ⟨(2464,2470),[13]⟩,
  ⟨(2484,2490),[24]⟩,
  ⟨(2512,2514),[21]⟩,
  ⟨(2586,2587),[15, 17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R408
