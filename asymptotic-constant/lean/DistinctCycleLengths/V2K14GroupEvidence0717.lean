module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R717
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 332), (272, 273), (288, 287), (312, 315), (284, 286), (349, 351), (284, 284), (333, 333), (268, 270), (325, 325), (337, 334), (325, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1193),[8]⟩,
  ⟨(1210,1212),[26]⟩,
  ⟨(1222,1225),[1]⟩,
  ⟨(1234,1236),[3]⟩,
  ⟨(1481,1488),[7]⟩,
  ⟨(1500,1506),[2]⟩,
  ⟨(1510,1511),[0]⟩,
  ⟨(1587,1592),[18]⟩,
  ⟨(1595,1604),[14]⟩,
  ⟨(1610,1612),[25]⟩,
  ⟨(1615,1619),[16]⟩,
  ⟨(1616,1620),[6]⟩,
  ⟨(1794,1798),[22]⟩,
  ⟨(1843,1846),[10]⟩,
  ⟨(1863,1865),[19]⟩,
  ⟨(1912,1915),[5]⟩,
  ⟨(2045,2049),[9]⟩,
  ⟨(2139,2150),[11]⟩,
  ⟨(2144,2148),[28]⟩,
  ⟨(2151,2153),[20]⟩,
  ⟨(2152,2155),[27]⟩,
  ⟨(2159,2165),[12]⟩,
  ⟨(2160,2167),[23]⟩,
  ⟨(2168,2173),[4]⟩,
  ⟨(2447,2451),[15]⟩,
  ⟨(2472,2477),[24]⟩,
  ⟨(2517,2518),[21]⟩,
  ⟨(2533,2536),[13]⟩,
  ⟨(2557,2558),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R717
