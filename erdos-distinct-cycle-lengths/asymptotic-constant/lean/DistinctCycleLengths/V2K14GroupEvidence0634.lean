module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R634
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 299), (272, 276), (314, 317), (292, 296), (301, 307), (298, 306), (346, 354), (264, 268), (291, 298), (285, 291), (322, 330), (346, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1190),[3]⟩,
  ⟨(1186,1211),[26]⟩,
  ⟨(1188,1212),[1]⟩,
  ⟨(1230,1253),[8]⟩,
  ⟨(1419,1445),[14]⟩,
  ⟨(1448,1471),[18]⟩,
  ⟨(1477,1507),[16]⟩,
  ⟨(1521,1554),[25]⟩,
  ⟨(1536,1564),[7]⟩,
  ⟨(1597,1633),[6]⟩,
  ⟨(1600,1629),[0, 2]⟩,
  ⟨(1785,1819),[22]⟩,
  ⟨(1813,1850),[5]⟩,
  ⟨(1816,1851),[10]⟩,
  ⟨(1834,1868),[19]⟩,
  ⟨(2050,2085),[20]⟩,
  ⟨(2065,2106),[23]⟩,
  ⟨(2077,2120),[11]⟩,
  ⟨(2094,2132),[27, 28]⟩,
  ⟨(2135,2182),[12]⟩,
  ⟨(2138,2178),[9]⟩,
  ⟨(2141,2185),[4]⟩,
  ⟨(2420,2466),[21]⟩,
  ⟨(2429,2479),[24]⟩,
  ⟨(2433,2476),[15]⟩,
  ⟨(2441,2489),[13]⟩,
  ⟨(2475,2522),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R634
