module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R945
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 294), (273, 272), (346, 346), (292, 291), (301, 302), (297, 301), (346, 348), (265, 264), (290, 293), (285, 286), (322, 325), (315, 312)]
def word : Nat → Nat := fun i => (masks0_67[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1191),[26]⟩,
  ⟨(1189,1193),[1]⟩,
  ⟨(1219,1224),[6]⟩,
  ⟨(1221,1224),[7]⟩,
  ⟨(1420,1422),[14]⟩,
  ⟨(1455,1458),[19]⟩,
  ⟨(1471,1476),[22]⟩,
  ⟨(1477,1483),[16]⟩,
  ⟨(1544,1546),[8]⟩,
  ⟨(1547,1553),[3]⟩,
  ⟨(1601,1602),[0]⟩,
  ⟨(1602,1603),[2]⟩,
  ⟨(1764,1767),[4]⟩,
  ⟨(1824,1829),[9]⟩,
  ⟨(1827,1829),[18]⟩,
  ⟨(1835,1843),[25]⟩,
  ⟨(2044,2045),[21]⟩,
  ⟨(2076,2085),[11]⟩,
  ⟨(2095,2097),[27]⟩,
  ⟨(2096,2098),[28]⟩,
  ⟨(2114,2125),[24]⟩,
  ⟨(2131,2135),[10]⟩,
  ⟨(2133,2146),[13]⟩,
  ⟨(2190,2202),[5]⟩,
  ⟨(2380,2386),[23]⟩,
  ⟨(2399,2403),[12]⟩,
  ⟨(2430,2434),[20]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R945
