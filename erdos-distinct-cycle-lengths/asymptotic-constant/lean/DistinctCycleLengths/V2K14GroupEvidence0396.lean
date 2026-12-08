module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R396
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 297), (300, 302), (312, 316), (264, 265), (304, 300), (288, 287), (320, 324), (288, 284), (260, 261), (328, 324), (328, 324), (352, 349)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1175,1180),[8]⟩,
  ⟨(1193,1196),[26]⟩,
  ⟨(1223,1228),[1]⟩,
  ⟨(1228,1229),[3]⟩,
  ⟨(1435,1436),[14]⟩,
  ⟨(1452,1463),[7]⟩,
  ⟨(1460,1472),[16]⟩,
  ⟨(1486,1488),[18]⟩,
  ⟨(1505,1516),[25]⟩,
  ⟨(1584,1586),[0]⟩,
  ⟨(1608,1616),[6]⟩,
  ⟨(1612,1615),[2]⟩,
  ⟨(1768,1774),[22]⟩,
  ⟨(1798,1800),[10]⟩,
  ⟨(1846,1856),[19]⟩,
  ⟨(1848,1856),[5]⟩,
  ⟨(2056,2060),[11]⟩,
  ⟨(2080,2088),[23]⟩,
  ⟨(2085,2092),[12]⟩,
  ⟨(2088,2092),[9]⟩,
  ⟨(2115,2124),[20]⟩,
  ⟨(2131,2140),[27]⟩,
  ⟨(2160,2168),[28]⟩,
  ⟨(2183,2188),[4]⟩,
  ⟨(2393,2396),[24]⟩,
  ⟨(2423,2428),[13]⟩,
  ⟨(2427,2428),[15]⟩,
  ⟨(2446,2448),[17]⟩,
  ⟨(2469,2476),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R396
