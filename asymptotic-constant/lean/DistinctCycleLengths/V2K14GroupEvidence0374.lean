module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R374
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (293, 295), (320, 320), (289, 285), (307, 311), (296, 299), (330, 331), (304, 307), (269, 268), (309, 305), (317, 319), (365, 364)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1211,1212),[26]⟩,
  ⟨(1218,1219),[3]⟩,
  ⟨(1221,1229),[1]⟩,
  ⟨(1228,1230),[8]⟩,
  ⟨(1486,1490),[14]⟩,
  ⟨(1508,1512),[7]⟩,
  ⟨(1513,1521),[16]⟩,
  ⟨(1521,1526),[18]⟩,
  ⟨(1551,1557),[25]⟩,
  ⟨(1617,1618),[6]⟩,
  ⟨(1625,1629),[2]⟩,
  ⟨(1626,1630),[0]⟩,
  ⟨(1812,1820),[22]⟩,
  ⟨(1835,1837),[10]⟩,
  ⟨(1853,1858),[5]⟩,
  ⟨(1903,1904),[19]⟩,
  ⟨(2087,2090),[11]⟩,
  ⟨(2117,2118),[12]⟩,
  ⟨(2125,2129),[9]⟩,
  ⟨(2138,2148),[23]⟩,
  ⟨(2139,2142),[20]⟩,
  ⟨(2177,2178),[28]⟩,
  ⟨(2178,2179),[27]⟩,
  ⟨(2204,2209),[4]⟩,
  ⟨(2447,2459),[24]⟩,
  ⟨(2464,2469),[13]⟩,
  ⟨(2504,2512),[15]⟩,
  ⟨(2510,2511),[21]⟩,
  ⟨(2525,2529),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R374
