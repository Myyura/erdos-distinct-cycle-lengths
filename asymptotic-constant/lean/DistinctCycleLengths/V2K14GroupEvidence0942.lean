module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R942
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 248), (297, 297), (306, 304), (322, 320), (282, 280), (303, 301), (323, 324), (338, 336), (268, 272), (244, 240), (332, 335), (328, 328)]
def word : Nat → Nat := fun i => (masks0_93[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1147,1148),[12]⟩,
  ⟨(1157,1160),[1]⟩,
  ⟨(1195,1196),[7]⟩,
  ⟨(1208,1212),[14]⟩,
  ⟨(1228,1233),[19]⟩,
  ⟨(1230,1234),[0]⟩,
  ⟨(1638,1640),[10]⟩,
  ⟨(1672,1674),[11]⟩,
  ⟨(1730,1735),[3]⟩,
  ⟨(1763,1764),[21]⟩,
  ⟨(1764,1769),[4]⟩,
  ⟨(1775,1776),[13]⟩,
  ⟨(1776,1782),[26]⟩,
  ⟨(1788,1796),[8]⟩,
  ⟨(1796,1797),[2]⟩,
  ⟨(1800,1806),[5]⟩,
  ⟨(1802,1811),[18]⟩,
  ⟨(1830,1834),[15]⟩,
  ⟨(1864,1868),[23]⟩,
  ⟨(1872,1877),[16]⟩,
  ⟨(1892,1896),[24]⟩,
  ⟨(1900,1905),[17]⟩,
  ⟨(2350,2360),[25]⟩,
  ⟨(2368,2374),[20]⟩,
  ⟨(2375,2376),[27]⟩,
  ⟨(2385,2386),[22]⟩,
  ⟨(2428,2432),[9]⟩,
  ⟨(2428,2434),[6]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R942
