module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R109
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(324, 330), (268, 270), (348, 346), (242, 247), (280, 284), (344, 348), (344, 344), (262, 261), (330, 335), (256, 256), (332, 326), (320, 316)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1172,1182),[8]⟩,
  ⟨(1192,1196),[26]⟩,
  ⟨(1204,1210),[1]⟩,
  ⟨(1216,1220),[3]⟩,
  ⟨(1432,1440),[18]⟩,
  ⟨(1440,1456),[14]⟩,
  ⟨(1460,1466),[16]⟩,
  ⟨(1586,1588),[25]⟩,
  ⟨(1588,1602),[7]⟩,
  ⟨(1590,1596),[6]⟩,
  ⟨(1602,1612),[2]⟩,
  ⟨(1616,1620),[0]⟩,
  ⟨(1704,1708),[19]⟩,
  ⟨(1816,1824),[10]⟩,
  ⟨(1884,1890),[5]⟩,
  ⟨(1896,1904),[22]⟩,
  ⟨(1988,1990),[20]⟩,
  ⟨(2108,2130),[11]⟩,
  ⟨(2110,2116),[28]⟩,
  ⟨(2120,2128),[27]⟩,
  ⟨(2128,2140),[12]⟩,
  ⟨(2128,2144),[23]⟩,
  ⟨(2136,2148),[4]⟩,
  ⟨(2144,2152),[9]⟩,
  ⟨(2348,2350),[21]⟩,
  ⟨(2408,2416),[15]⟩,
  ⟨(2496,2504),[13]⟩,
  ⟨(2516,2518),[17]⟩,
  ⟨(2564,2574),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R109
