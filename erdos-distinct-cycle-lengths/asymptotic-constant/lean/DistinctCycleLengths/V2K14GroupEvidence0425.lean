module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R425
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 294), (273, 272), (315, 312), (292, 291), (301, 302), (297, 301), (346, 348), (265, 264), (290, 293), (285, 286), (322, 325), (346, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1170,1171),[3]⟩,
  ⟨(1186,1191),[26]⟩,
  ⟨(1189,1193),[1]⟩,
  ⟨(1229,1232),[8]⟩,
  ⟨(1420,1422),[14]⟩,
  ⟨(1447,1450),[18]⟩,
  ⟨(1477,1483),[16]⟩,
  ⟨(1520,1529),[25]⟩,
  ⟨(1536,1538),[7]⟩,
  ⟨(1596,1606),[6]⟩,
  ⟨(1601,1602),[0]⟩,
  ⟨(1602,1603),[2]⟩,
  ⟨(1786,1790),[22]⟩,
  ⟨(1813,1820),[5]⟩,
  ⟨(1816,1821),[10]⟩,
  ⟨(1835,1837),[19]⟩,
  ⟨(2052,2053),[20]⟩,
  ⟨(2065,2072),[23]⟩,
  ⟨(2076,2085),[11]⟩,
  ⟨(2095,2097),[27]⟩,
  ⟨(2096,2098),[28]⟩,
  ⟨(2133,2146),[12]⟩,
  ⟨(2139,2143),[9]⟩,
  ⟨(2141,2149),[4]⟩,
  ⟨(2422,2426),[21]⟩,
  ⟨(2429,2439),[24]⟩,
  ⟨(2435,2436),[15]⟩,
  ⟨(2440,2448),[13]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R425
