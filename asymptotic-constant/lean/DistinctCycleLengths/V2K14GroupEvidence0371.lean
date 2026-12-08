module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R371
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (289, 291), (320, 320), (297, 293), (299, 303), (290, 293), (328, 329), (298, 301), (271, 270), (317, 313), (313, 315), (367, 366)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1205,1213),[1]⟩,
  ⟨(1213,1214),[26]⟩,
  ⟨(1216,1217),[3]⟩,
  ⟨(1232,1234),[8]⟩,
  ⟨(1478,1482),[14]⟩,
  ⟨(1497,1505),[16]⟩,
  ⟨(1516,1520),[7]⟩,
  ⟨(1531,1536),[18]⟩,
  ⟨(1539,1545),[25]⟩,
  ⟨(1615,1616),[6]⟩,
  ⟨(1617,1621),[2]⟩,
  ⟨(1618,1622),[0]⟩,
  ⟨(1796,1804),[22]⟩,
  ⟨(1839,1841),[10]⟩,
  ⟨(1843,1848),[5]⟩,
  ⟨(1905,1906),[19]⟩,
  ⟨(2093,2096),[11]⟩,
  ⟨(2115,2116),[12]⟩,
  ⟨(2117,2121),[9]⟩,
  ⟨(2118,2128),[23]⟩,
  ⟨(2133,2136),[20]⟩,
  ⟨(2175,2176),[28]⟩,
  ⟨(2176,2177),[27]⟩,
  ⟨(2194,2199),[4]⟩,
  ⟨(2423,2435),[24]⟩,
  ⟨(2474,2479),[13]⟩,
  ⟨(2488,2496),[15]⟩,
  ⟨(2512,2513),[21]⟩,
  ⟨(2517,2521),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R371
