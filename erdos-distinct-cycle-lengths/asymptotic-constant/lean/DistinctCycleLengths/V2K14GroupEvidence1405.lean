module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1405
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 311), (305, 309), (372, 374), (287, 283), (302, 305), (259, 257), (325, 324), (281, 278), (299, 295), (282, 285), (301, 300), (313, 310)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1181,1183),[14]⟩,
  ⟨(1193,1201),[8]⟩,
  ⟨(1218,1225),[3]⟩,
  ⟨(1219,1221),[6]⟩,
  ⟨(1423,1430),[16]⟩,
  ⟨(1439,1446),[25]⟩,
  ⟨(1440,1453),[24]⟩,
  ⟨(1477,1482),[1]⟩,
  ⟨(1567,1575),[5]⟩,
  ⟨(1580,1582),[21]⟩,
  ⟨(1587,1593),[7]⟩,
  ⟨(1622,1624),[0]⟩,
  ⟨(1788,1791),[18]⟩,
  ⟨(1792,1796),[12]⟩,
  ⟨(1808,1810),[22]⟩,
  ⟨(1874,1875),[2]⟩,
  ⟨(2042,2049),[19]⟩,
  ⟨(2064,2067),[11]⟩,
  ⟨(2065,2074),[10]⟩,
  ⟨(2096,2101),[4]⟩,
  ⟨(2130,2134),[20]⟩,
  ⟨(2151,2153),[28]⟩,
  ⟨(2158,2164),[13]⟩,
  ⟨(2183,2185),[15]⟩,
  ⟨(2405,2407),[27]⟩,
  ⟨(2415,2418),[26]⟩,
  ⟨(2437,2448),[17]⟩,
  ⟨(2444,2449),[23]⟩,
  ⟨(2447,2450),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1405
