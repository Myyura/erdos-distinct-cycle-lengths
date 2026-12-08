module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1554
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(258, 253), (332, 338), (335, 335), (334, 340), (335, 336), (332, 337), (331, 340), (258, 250), (329, 337), (258, 258), (337, 334), (262, 252)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1190),[0]⟩,
  ⟨(1177,1182),[26]⟩,
  ⟨(1181,1182),[15]⟩,
  ⟨(1184,1188),[6]⟩,
  ⟨(1585,1600),[22]⟩,
  ⟨(1587,1605),[7]⟩,
  ⟨(1588,1608),[3]⟩,
  ⟨(1591,1605),[8]⟩,
  ⟨(1593,1605),[13]⟩,
  ⟨(1594,1598),[1]⟩,
  ⟨(1596,1597),[17]⟩,
  ⟨(1596,1598),[2]⟩,
  ⟨(1843,1863),[11]⟩,
  ⟨(1849,1850),[25]⟩,
  ⟨(1851,1856),[16]⟩,
  ⟨(1854,1856),[5]⟩,
  ⟨(2101,2116),[18]⟩,
  ⟨(2104,2111),[28]⟩,
  ⟨(2105,2106),[23]⟩,
  ⟨(2106,2107),[27]⟩,
  ⟨(2106,2113),[19]⟩,
  ⟨(2108,2114),[4]⟩,
  ⟨(2109,2113),[14]⟩,
  ⟨(2110,2113),[20]⟩,
  ⟨(2515,2522),[24]⟩,
  ⟨(2515,2531),[10]⟩,
  ⟨(2517,2533),[12]⟩,
  ⟨(2520,2531),[21]⟩,
  ⟨(2665,2697),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1554
