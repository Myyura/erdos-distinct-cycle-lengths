module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1204
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(343, 346), (240, 258), (252, 234), (360, 343), (336, 331), (300, 331), (324, 331), (289, 268), (317, 324), (284, 287), (324, 331), (289, 292)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1190,1210),[26]⟩,
  ⟨(1203,1220),[0]⟩,
  ⟨(1215,1232),[15]⟩,
  ⟨(1221,1241),[6]⟩,
  ⟨(1400,1441),[3]⟩,
  ⟨(1405,1446),[2]⟩,
  ⟨(1415,1422),[22]⟩,
  ⟨(1543,1597),[1]⟩,
  ⟨(1578,1596),[7]⟩,
  ⟨(1604,1609),[17]⟩,
  ⟨(1616,1621),[13]⟩,
  ⟨(1621,1626),[8]⟩,
  ⟨(1726,1766),[16]⟩,
  ⟨(1843,1877),[25]⟩,
  ⟨(1844,1889),[11]⟩,
  ⟨(1860,1863),[5]⟩,
  ⟨(1994,1995),[28]⟩,
  ⟨(2116,2176),[4]⟩,
  ⟨(2133,2145),[27]⟩,
  ⟨(2138,2150),[23]⟩,
  ⟨(2140,2152),[19]⟩,
  ⟨(2145,2157),[18]⟩,
  ⟨(2157,2169),[14]⟩,
  ⟨(2182,2183),[20]⟩,
  ⟨(2378,2400),[12]⟩,
  ⟨(2383,2409),[21]⟩,
  ⟨(2453,2483),[9]⟩,
  ⟨(2485,2496),[24]⟩,
  ⟨(2497,2556),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1204
