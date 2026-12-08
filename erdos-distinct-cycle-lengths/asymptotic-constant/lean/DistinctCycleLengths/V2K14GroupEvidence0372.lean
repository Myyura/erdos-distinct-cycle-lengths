module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R372
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (288, 290), (320, 320), (299, 295), (297, 301), (288, 291), (328, 329), (296, 299), (271, 270), (319, 315), (312, 314), (367, 366)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1209),[1]⟩,
  ⟨(1213,1214),[26]⟩,
  ⟨(1215,1216),[3]⟩,
  ⟨(1232,1234),[8]⟩,
  ⟨(1475,1479),[14]⟩,
  ⟨(1492,1500),[16]⟩,
  ⟨(1518,1522),[7]⟩,
  ⟨(1533,1538),[18]⟩,
  ⟨(1534,1540),[25]⟩,
  ⟨(1614,1615),[6]⟩,
  ⟨(1615,1619),[2]⟩,
  ⟨(1616,1620),[0]⟩,
  ⟨(1791,1799),[22]⟩,
  ⟨(1839,1841),[10]⟩,
  ⟨(1840,1845),[5]⟩,
  ⟨(1905,1906),[19]⟩,
  ⟨(2094,2097),[11]⟩,
  ⟨(2111,2121),[23]⟩,
  ⟨(2114,2115),[12]⟩,
  ⟨(2115,2119),[9]⟩,
  ⟨(2131,2134),[20]⟩,
  ⟨(2173,2174),[28]⟩,
  ⟨(2174,2175),[27]⟩,
  ⟨(2191,2196),[4]⟩,
  ⟨(2416,2428),[24]⟩,
  ⟨(2475,2480),[13]⟩,
  ⟨(2483,2491),[15]⟩,
  ⟨(2512,2513),[21]⟩,
  ⟨(2514,2518),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R372
