module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1326
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 301), (302, 299), (351, 349), (314, 318), (289, 291), (238, 235), (328, 329), (296, 297), (313, 316), (280, 281), (295, 293), (319, 317)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1164,1171),[3]⟩,
  ⟨(1184,1189),[1]⟩,
  ⟨(1217,1223),[26]⟩,
  ⟨(1235,1242),[8]⟩,
  ⟨(1432,1434),[16]⟩,
  ⟨(1450,1453),[14]⟩,
  ⟨(1455,1460),[6]⟩,
  ⟨(1458,1461),[25]⟩,
  ⟨(1544,1546),[18]⟩,
  ⟨(1587,1590),[0]⟩,
  ⟨(1587,1595),[2]⟩,
  ⟨(1609,1613),[7]⟩,
  ⟨(1750,1756),[5]⟩,
  ⟨(1825,1828),[22]⟩,
  ⟨(1826,1833),[19]⟩,
  ⟨(1844,1846),[10]⟩,
  ⟨(2053,2059),[4]⟩,
  ⟨(2056,2060),[23]⟩,
  ⟨(2057,2063),[12]⟩,
  ⟨(2078,2079),[11]⟩,
  ⟨(2127,2128),[20]⟩,
  ⟨(2151,2152),[27]⟩,
  ⟨(2152,2156),[28]⟩,
  ⟨(2192,2195),[9]⟩,
  ⟨(2410,2413),[13]⟩,
  ⟨(2411,2413),[24]⟩,
  ⟨(2435,2437),[15, 21]⟩,
  ⟨(2439,2444),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1326
