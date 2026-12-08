module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R61
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 141), (156, 160), (152, 154), (140, 136), (142, 141), (156, 156), (162, 162), (160, 158), (156, 155), (132, 132), (158, 157), (182, 179)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1204),[3]⟩,
  ⟨(1196,1198),[1]⟩,
  ⟨(1214,1220),[26]⟩,
  ⟨(1222,1240),[8]⟩,
  ⟨(1442,1452),[18]⟩,
  ⟨(1496,1504),[7]⟩,
  ⟨(1496,1512),[16]⟩,
  ⟨(1502,1508),[14]⟩,
  ⟨(1554,1560),[0]⟩,
  ⟨(1572,1580),[6]⟩,
  ⟨(1610,1624),[25]⟩,
  ⟨(1620,1624),[2]⟩,
  ⟨(1762,1764),[5]⟩,
  ⟨(1816,1836),[19]⟩,
  ⟨(1856,1868),[10]⟩,
  ⟨(1884,1890),[22]⟩,
  ⟨(2076,2080),[20]⟩,
  ⟨(2078,2092),[12]⟩,
  ⟨(2084,2088),[11]⟩,
  ⟨(2120,2132),[27]⟩,
  ⟨(2130,2132),[9]⟩,
  ⟨(2142,2144),[4]⟩,
  ⟨(2180,2188),[23]⟩,
  ⟨(2190,2192),[28]⟩,
  ⟨(2420,2436),[13]⟩,
  ⟨(2448,2456),[24]⟩,
  ⟨(2450,2464),[21]⟩,
  ⟨(2486,2504),[17]⟩,
  ⟨(2492,2500),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R61
