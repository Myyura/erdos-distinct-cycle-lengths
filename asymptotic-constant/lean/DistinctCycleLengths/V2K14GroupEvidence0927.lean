module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R927
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 338), (255, 257), (334, 332), (328, 329), (265, 268), (326, 324), (330, 330), (330, 334), (275, 271), (271, 269), (318, 316), (334, 332)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1179),[1]⟩,
  ⟨(1182,1186),[3]⟩,
  ⟨(1200,1202),[8]⟩,
  ⟨(1204,1206),[26]⟩,
  ⟨(1567,1571),[2, 16]⟩,
  ⟨(1571,1579),[6]⟩,
  ⟨(1577,1582),[14]⟩,
  ⟨(1577,1583),[25]⟩,
  ⟨(1600,1601),[0]⟩,
  ⟨(1600,1605),[7]⟩,
  ⟨(1601,1602),[18]⟩,
  ⟨(1843,1848),[10]⟩,
  ⟨(1847,1852),[5]⟩,
  ⟨(1848,1850),[22]⟩,
  ⟨(1858,1862),[19]⟩,
  ⟨(2101,2105),[20]⟩,
  ⟨(2103,2105),[9]⟩,
  ⟨(2107,2113),[12]⟩,
  ⟨(2111,2117),[28]⟩,
  ⟨(2118,2119),[4]⟩,
  ⟨(2118,2123),[11]⟩,
  ⟨(2123,2124),[23]⟩,
  ⟨(2144,2147),[27]⟩,
  ⟨(2502,2506),[15]⟩,
  ⟨(2504,2505),[21]⟩,
  ⟨(2511,2524),[13]⟩,
  ⟨(2513,2516),[24]⟩,
  ⟨(2635,2638),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R927
