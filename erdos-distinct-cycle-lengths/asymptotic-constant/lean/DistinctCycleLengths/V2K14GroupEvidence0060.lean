module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R60
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(158, 159), (140, 139), (156, 153), (148, 147), (150, 151), (162, 166), (152, 155), (180, 179), (132, 135), (148, 149), (164, 167), (164, 164)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1194),[8]⟩,
  ⟨(1212,1214),[3]⟩,
  ⟨(1224,1232),[1]⟩,
  ⟨(1224,1236),[26]⟩,
  ⟨(1492,1498),[7]⟩,
  ⟨(1552,1556),[2]⟩,
  ⟨(1560,1564),[0]⟩,
  ⟨(1574,1580),[18]⟩,
  ⟨(1576,1580),[14]⟩,
  ⟨(1580,1602),[6]⟩,
  ⟨(1604,1622),[25]⟩,
  ⟨(1608,1620),[16]⟩,
  ⟨(1812,1822),[10]⟩,
  ⟨(1844,1854),[22]⟩,
  ⟨(1876,1890),[5]⟩,
  ⟨(1884,1890),[19]⟩,
  ⟨(2080,2100),[11]⟩,
  ⟨(2084,2094),[9]⟩,
  ⟨(2112,2140),[12]⟩,
  ⟨(2148,2166),[4]⟩,
  ⟨(2168,2172),[28]⟩,
  ⟨(2170,2172),[20]⟩,
  ⟨(2172,2186),[23]⟩,
  ⟨(2176,2180),[27]⟩,
  ⟨(2464,2480),[13]⟩,
  ⟨(2504,2508),[15]⟩,
  ⟨(2508,2518),[21]⟩,
  ⟨(2508,2530),[24]⟩,
  ⟨(2568,2580),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R60
