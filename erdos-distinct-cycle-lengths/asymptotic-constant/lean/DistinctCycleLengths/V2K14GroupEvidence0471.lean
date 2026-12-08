module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R471
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 284), (292, 292), (322, 316), (313, 308), (268, 268), (334, 333), (328, 325), (331, 333), (273, 276), (270, 276), (359, 365), (331, 325)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1177,1185),[8]⟩,
  ⟨(1197,1209),[1]⟩,
  ⟨(1202,1210),[26]⟩,
  ⟨(1217,1218),[3]⟩,
  ⟨(1509,1514),[7]⟩,
  ⟨(1514,1517),[18]⟩,
  ⟨(1518,1527),[0]⟩,
  ⟨(1548,1550),[14]⟩,
  ⟨(1605,1607),[16]⟩,
  ⟨(1622,1624),[6]⟩,
  ⟨(1623,1632),[2]⟩,
  ⟨(1628,1632),[25]⟩,
  ⟨(1831,1842),[5]⟩,
  ⟨(1835,1841),[19]⟩,
  ⟨(1846,1850),[10]⟩,
  ⟨(1875,1880),[22]⟩,
  ⟨(2073,2078),[27]⟩,
  ⟨(2088,2094),[11]⟩,
  ⟨(2101,2103),[4]⟩,
  ⟨(2107,2111),[23]⟩,
  ⟨(2145,2151),[12]⟩,
  ⟨(2150,2155),[9]⟩,
  ⟨(2155,2158),[20]⟩,
  ⟨(2178,2183),[28]⟩,
  ⟨(2480,2483),[13]⟩,
  ⟨(2493,2500),[24]⟩,
  ⟨(2500,2519),[15]⟩,
  ⟨(2502,2508),[21]⟩,
  ⟨(2589,2596),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R471
