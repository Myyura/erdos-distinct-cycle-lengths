module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R998
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(337, 325), (296, 310), (326, 322), (268, 270), (268, 270), (324, 326), (336, 338), (276, 266), (344, 350), (277, 262), (332, 334), (322, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1202,1218),[8]⟩,
  ⟨(1216,1233),[26]⟩,
  ⟨(1220,1223),[3]⟩,
  ⟨(1233,1239),[1]⟩,
  ⟨(1445,1484),[18]⟩,
  ⟨(1466,1468),[16]⟩,
  ⟨(1497,1501),[14]⟩,
  ⟨(1583,1589),[0]⟩,
  ⟨(1588,1591),[6]⟩,
  ⟨(1598,1604),[25]⟩,
  ⟨(1605,1611),[7]⟩,
  ⟨(1612,1632),[2]⟩,
  ⟨(1734,1747),[19]⟩,
  ⟨(1839,1864),[5]⟩,
  ⟨(1899,1917),[10]⟩,
  ⟨(1902,1912),[22]⟩,
  ⟨(2034,2043),[20]⟩,
  ⟨(2123,2150),[27]⟩,
  ⟨(2149,2150),[12]⟩,
  ⟨(2159,2160),[4]⟩,
  ⟨(2167,2175),[23]⟩,
  ⟨(2170,2194),[9]⟩,
  ⟨(2172,2173),[28]⟩,
  ⟨(2181,2182),[11]⟩,
  ⟨(2416,2430),[15]⟩,
  ⟨(2433,2444),[21]⟩,
  ⟨(2509,2521),[17]⟩,
  ⟨(2517,2530),[13]⟩,
  ⟨(2531,2543),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R998
