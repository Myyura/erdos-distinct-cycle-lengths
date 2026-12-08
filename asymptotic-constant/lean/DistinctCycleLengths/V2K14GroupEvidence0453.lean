module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R453
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 285), (340, 341), (294, 290), (318, 314), (261, 264), (340, 340), (272, 272), (318, 314), (351, 349), (273, 275), (327, 326), (289, 291)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1210,1214),[26]⟩,
  ⟨(1212,1216),[1]⟩,
  ⟨(1218,1219),[8]⟩,
  ⟨(1246,1247),[3]⟩,
  ⟨(1400,1402),[0]⟩,
  ⟨(1478,1487),[18]⟩,
  ⟨(1501,1504),[6]⟩,
  ⟨(1510,1519),[7]⟩,
  ⟨(1520,1522),[2]⟩,
  ⟨(1558,1564),[16]⟩,
  ⟨(1594,1600),[14]⟩,
  ⟨(1620,1625),[25]⟩,
  ⟨(1730,1731),[19]⟩,
  ⟨(1779,1780),[5]⟩,
  ⟨(1906,1909),[10]⟩,
  ⟨(1906,1915),[22]⟩,
  ⟨(2059,2068),[4]⟩,
  ⟨(2068,2070),[27]⟩,
  ⟨(2124,2131),[20]⟩,
  ⟨(2140,2142),[12]⟩,
  ⟨(2156,2163),[9]⟩,
  ⟨(2176,2178),[11]⟩,
  ⟨(2183,2184),[23]⟩,
  ⟨(2186,2192),[28]⟩,
  ⟨(2418,2421),[21]⟩,
  ⟨(2426,2432),[15]⟩,
  ⟨(2432,2442),[17]⟩,
  ⟨(2440,2447),[24]⟩,
  ⟨(2470,2476),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R453
