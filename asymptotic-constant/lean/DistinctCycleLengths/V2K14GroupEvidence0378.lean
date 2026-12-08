module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R378
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(354, 358), (240, 240), (290, 291), (352, 349), (328, 328), (310, 306), (338, 339), (240, 237), (234, 238), (304, 301), (314, 315), (307, 305)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1115,1116),[26]⟩,
  ⟨(1138,1144),[3]⟩,
  ⟨(1220,1221),[8]⟩,
  ⟨(1236,1241),[1]⟩,
  ⟨(1401,1405),[25]⟩,
  ⟨(1489,1490),[2]⟩,
  ⟨(1490,1496),[14]⟩,
  ⟨(1535,1544),[16]⟩,
  ⟨(1536,1540),[18]⟩,
  ⟨(1566,1573),[6]⟩,
  ⟨(1568,1575),[7]⟩,
  ⟨(1617,1621),[0]⟩,
  ⟨(1651,1652),[22]⟩,
  ⟨(1801,1805),[10]⟩,
  ⟨(1859,1869),[19]⟩,
  ⟨(1899,1900),[5]⟩,
  ⟨(1927,1929),[28]⟩,
  ⟨(2012,2013),[23]⟩,
  ⟨(2057,2058),[27]⟩,
  ⟨(2061,2068),[20]⟩,
  ⟨(2096,2100),[9]⟩,
  ⟨(2131,2132),[11]⟩,
  ⟨(2176,2180),[12]⟩,
  ⟨(2177,2181),[4]⟩,
  ⟨(2395,2405),[15]⟩,
  ⟨(2408,2412),[24]⟩,
  ⟨(2444,2449),[21]⟩,
  ⟨(2463,2465),[13]⟩,
  ⟨(2500,2505),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R378
