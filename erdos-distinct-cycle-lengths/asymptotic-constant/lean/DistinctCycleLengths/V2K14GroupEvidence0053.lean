module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R53
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(172, 172), (153, 150), (153, 156), (173, 176), (151, 154), (156, 158), (130, 130), (160, 164), (152, 148), (151, 148), (135, 132), (139, 138)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1186),[26]⟩,
  ⟨(1216,1222),[1]⟩,
  ⟨(1224,1226),[3]⟩,
  ⟨(1230,1232),[8]⟩,
  ⟨(1412,1420),[2]⟩,
  ⟨(1412,1422),[6]⟩,
  ⟨(1480,1484),[25]⟩,
  ⟨(1490,1500),[0]⟩,
  ⟨(1550,1568),[16]⟩,
  ⟨(1560,1564),[7]⟩,
  ⟨(1618,1632),[18]⟩,
  ⟨(1628,1640),[14]⟩,
  ⟨(1808,1812),[22]⟩,
  ⟨(1808,1820),[19]⟩,
  ⟨(1832,1848),[10]⟩,
  ⟨(1836,1840),[5]⟩,
  ⟨(2072,2086),[28]⟩,
  ⟨(2092,2094),[9]⟩,
  ⟨(2092,2096),[12]⟩,
  ⟨(2100,2104),[4]⟩,
  ⟨(2152,2160),[20]⟩,
  ⟨(2156,2160),[27]⟩,
  ⟨(2164,2174),[11]⟩,
  ⟨(2166,2168),[23]⟩,
  ⟨(2418,2428),[24]⟩,
  ⟨(2420,2426),[21]⟩,
  ⟨(2430,2452),[15]⟩,
  ⟨(2436,2452),[17]⟩,
  ⟨(2456,2462),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R53
