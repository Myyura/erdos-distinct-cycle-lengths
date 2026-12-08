module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1617
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(325, 328), (296, 304), (321, 325), (271, 272), (270, 271), (321, 321), (333, 336), (270, 269), (346, 348), (269, 263), (332, 333), (323, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1207,1213),[3]⟩,
  ⟨(1210,1219),[8]⟩,
  ⟨(1216,1218),[26]⟩,
  ⟨(1223,1236),[1]⟩,
  ⟨(1456,1457),[18]⟩,
  ⟨(1464,1466),[16]⟩,
  ⟨(1483,1494),[14]⟩,
  ⟨(1572,1588),[0]⟩,
  ⟨(1578,1581),[6]⟩,
  ⟨(1592,1599),[25]⟩,
  ⟨(1596,1609),[7]⟩,
  ⟨(1605,1626),[2]⟩,
  ⟨(1736,1739),[19]⟩,
  ⟨(1838,1841),[5]⟩,
  ⟨(1887,1903),[22]⟩,
  ⟨(1893,1913),[10]⟩,
  ⟨(2029,2037),[20]⟩,
  ⟨(2124,2132),[27]⟩,
  ⟨(2137,2151),[4]⟩,
  ⟨(2142,2144),[12]⟩,
  ⟨(2151,2169),[23]⟩,
  ⟨(2157,2170),[28]⟩,
  ⟨(2161,2172),[11]⟩,
  ⟨(2169,2189),[9]⟩,
  ⟨(2405,2426),[15]⟩,
  ⟨(2419,2433),[21]⟩,
  ⟨(2496,2512),[17]⟩,
  ⟨(2508,2518),[13]⟩,
  ⟨(2518,2531),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1617
