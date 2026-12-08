module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1286
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 315), (304, 305), (319, 319), (320, 321), (297, 295), (338, 338), (335, 335), (288, 290), (297, 295), (224, 225), (322, 322), (320, 321)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1144,1145),[26]⟩,
  ⟨(1185,1187),[3]⟩,
  ⟨(1232,1234),[8]⟩,
  ⟨(1237,1240),[1]⟩,
  ⟨(1468,1470),[18]⟩,
  ⟨(1539,1541),[6]⟩,
  ⟨(1565,1566),[16, 25]⟩,
  ⟨(1567,1569),[14]⟩,
  ⟨(1585,1588),[0, 7]⟩,
  ⟨(1600,1602),[2]⟩,
  ⟨(1784,1787),[19]⟩,
  ⟨(1814,1817),[5]⟩,
  ⟨(1879,1880),[10]⟩,
  ⟨(1881,1882),[22]⟩,
  ⟨(2060,2062),[27]⟩,
  ⟨(2074,2077),[20, 28]⟩,
  ⟨(2131,2133),[12]⟩,
  ⟨(2134,2135),[4, 11]⟩,
  ⟨(2159,2161),[23]⟩,
  ⟨(2192,2194),[9]⟩,
  ⟨(2430,2434),[21]⟩,
  ⟨(2456,2457),[13]⟩,
  ⟨(2509,2513),[24]⟩,
  ⟨(2521,2524),[15]⟩,
  ⟨(2559,2561),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1286
