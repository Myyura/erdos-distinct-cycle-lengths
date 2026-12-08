module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R113
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(297, 297), (246, 248), (306, 304), (332, 335), (303, 301), (282, 280), (323, 324), (268, 272), (244, 240), (338, 336), (322, 320), (328, 328)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1172),[3]⟩,
  ⟨(1176,1178),[26]⟩,
  ⟨(1195,1196),[16]⟩,
  ⟨(1197,1200),[1]⟩,
  ⟨(1200,1202),[7]⟩,
  ⟨(1230,1234),[0]⟩,
  ⟨(1638,1640),[21]⟩,
  ⟨(1672,1674),[22]⟩,
  ⟨(1730,1735),[9]⟩,
  ⟨(1748,1751),[23]⟩,
  ⟨(1748,1756),[14]⟩,
  ⟨(1750,1756),[25]⟩,
  ⟨(1764,1769),[10]⟩,
  ⟨(1790,1794),[4]⟩,
  ⟨(1803,1804),[19]⟩,
  ⟨(1828,1830),[8]⟩,
  ⟨(1828,1837),[13]⟩,
  ⟨(1836,1837),[2]⟩,
  ⟨(1864,1868),[17]⟩,
  ⟨(1872,1877),[5]⟩,
  ⟨(1892,1896),[18]⟩,
  ⟨(1900,1905),[6]⟩,
  ⟨(2356,2359),[27]⟩,
  ⟨(2376,2379),[24]⟩,
  ⟨(2388,2390),[11]⟩,
  ⟨(2388,2392),[15]⟩,
  ⟨(2402,2415),[12]⟩,
  ⟨(2425,2426),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R113
