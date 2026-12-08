module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1419
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(172, 172), (153, 150), (153, 156), (173, 176), (151, 154), (156, 158), (135, 132), (160, 164), (152, 148), (151, 148), (139, 138), (130, 130)]
def word : Nat → Nat := fun i => (masks0_43[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1206),[22]⟩,
  ⟨(1212,1224),[0]⟩,
  ⟨(1224,1226),[3]⟩,
  ⟨(1230,1232),[9]⟩,
  ⟨(1412,1420),[2]⟩,
  ⟨(1412,1422),[6]⟩,
  ⟨(1456,1464),[28]⟩,
  ⟨(1492,1500),[1]⟩,
  ⟨(1530,1544),[19]⟩,
  ⟨(1556,1570),[7]⟩,
  ⟨(1618,1632),[18]⟩,
  ⟨(1628,1640),[14]⟩,
  ⟨(1796,1808),[25]⟩,
  ⟨(1824,1826),[4]⟩,
  ⟨(1828,1844),[16]⟩,
  ⟨(1838,1840),[10]⟩,
  ⟨(2086,2088),[24]⟩,
  ⟨(2092,2094),[8]⟩,
  ⟨(2092,2096),[12]⟩,
  ⟨(2114,2116),[5]⟩,
  ⟨(2152,2176),[15]⟩,
  ⟨(2156,2160),[27]⟩,
  ⟨(2166,2168),[23]⟩,
  ⟨(2180,2184),[11]⟩,
  ⟨(2396,2408),[26]⟩,
  ⟨(2420,2426),[21]⟩,
  ⟨(2430,2436),[20]⟩,
  ⟨(2436,2452),[17]⟩,
  ⟨(2440,2452),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1419
