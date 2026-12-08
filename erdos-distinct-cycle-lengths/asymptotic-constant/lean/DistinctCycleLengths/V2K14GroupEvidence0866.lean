module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R866
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(343, 343), (311, 308), (299, 302), (339, 342), (295, 298), (307, 309), (275, 272), (311, 315), (311, 307), (307, 304), (279, 278), (259, 259)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1202),[0]⟩,
  ⟨(1203,1204),[22]⟩,
  ⟨(1223,1224),[3]⟩,
  ⟨(1224,1225),[9]⟩,
  ⟨(1419,1423),[2]⟩,
  ⟨(1422,1427),[6]⟩,
  ⟨(1463,1467),[28]⟩,
  ⟨(1499,1503),[1]⟩,
  ⟨(1511,1518),[19]⟩,
  ⟨(1572,1579),[7]⟩,
  ⟨(1599,1606),[18]⟩,
  ⟨(1611,1617),[14]⟩,
  ⟨(1806,1814),[16]⟩,
  ⟨(1808,1814),[25]⟩,
  ⟨(1821,1822),[4]⟩,
  ⟨(1830,1831),[10]⟩,
  ⟨(2077,2078),[24]⟩,
  ⟨(2088,2089),[8]⟩,
  ⟨(2091,2093),[12]⟩,
  ⟨(2105,2106),[5]⟩,
  ⟨(2121,2133),[15]⟩,
  ⟨(2145,2147),[27]⟩,
  ⟨(2157,2158),[23]⟩,
  ⟨(2179,2181),[11]⟩,
  ⟨(2406,2412),[26]⟩,
  ⟨(2412,2420),[17]⟩,
  ⟨(2416,2419),[20]⟩,
  ⟨(2421,2424),[21]⟩,
  ⟨(2450,2456),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R866
