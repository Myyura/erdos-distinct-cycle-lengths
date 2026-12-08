module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1623
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(339, 322), (274, 283), (335, 341), (334, 343), (314, 317), (279, 277), (326, 326), (275, 261), (251, 254), (330, 347), (297, 297), (303, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1182,1188),[26]⟩,
  ⟨(1202,1236),[8]⟩,
  ⟨(1218,1248),[3]⟩,
  ⟨(1219,1224),[1]⟩,
  ⟨(1405,1411),[25]⟩,
  ⟨(1486,1501),[14]⟩,
  ⟨(1495,1499),[16]⟩,
  ⟨(1535,1569),[2, 6]⟩,
  ⟨(1585,1586),[7]⟩,
  ⟨(1613,1614),[18]⟩,
  ⟨(1617,1628),[0]⟩,
  ⟨(1740,1742),[22]⟩,
  ⟨(1798,1821),[10]⟩,
  ⟨(1882,1916),[19]⟩,
  ⟨(1894,1901),[5]⟩,
  ⟨(2035,2036),[23]⟩,
  ⟨(2065,2105),[28]⟩,
  ⟨(2131,2161),[9, 12]⟩,
  ⟨(2133,2152),[11]⟩,
  ⟨(2147,2164),[27]⟩,
  ⟨(2159,2189),[20]⟩,
  ⟨(2165,2194),[4]⟩,
  ⟨(2395,2416),[24]⟩,
  ⟨(2440,2470),[15]⟩,
  ⟨(2468,2503),[13]⟩,
  ⟨(2478,2501),[21]⟩,
  ⟨(2488,2489),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1623
