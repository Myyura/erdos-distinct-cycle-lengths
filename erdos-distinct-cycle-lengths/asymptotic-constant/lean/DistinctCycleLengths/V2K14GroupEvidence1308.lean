module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1308
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 294), (273, 272), (331, 329), (295, 296), (301, 302), (294, 296), (346, 348), (265, 264), (290, 293), (285, 286), (322, 325), (330, 329)]
def word : Nat → Nat := fun i => (masks0_76[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1191),[26]⟩,
  ⟨(1189,1193),[1]⟩,
  ⟨(1204,1205),[3]⟩,
  ⟨(1236,1243),[10]⟩,
  ⟨(1420,1422),[14]⟩,
  ⟨(1447,1448),[18]⟩,
  ⟨(1477,1483),[16]⟩,
  ⟨(1481,1484),[23]⟩,
  ⟨(1534,1538),[7]⟩,
  ⟨(1557,1561),[4]⟩,
  ⟨(1601,1602),[0]⟩,
  ⟨(1602,1603),[2]⟩,
  ⟨(1781,1786),[8]⟩,
  ⟨(1807,1810),[5]⟩,
  ⟨(1820,1824),[22]⟩,
  ⟨(1842,1848),[21]⟩,
  ⟨(2068,2073),[25]⟩,
  ⟨(2076,2085),[11]⟩,
  ⟨(2091,2096),[20]⟩,
  ⟨(2095,2097),[27]⟩,
  ⟨(2096,2098),[28]⟩,
  ⟨(2133,2146),[13]⟩,
  ⟨(2144,2150),[6]⟩,
  ⟨(2177,2187),[9]⟩,
  ⟨(2387,2391),[19]⟩,
  ⟨(2399,2403),[12]⟩,
  ⟨(2423,2429),[24]⟩,
  ⟨(2435,2436),[15]⟩,
  ⟨(2476,2481),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1308
