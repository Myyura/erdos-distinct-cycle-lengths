module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1504
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 304), (295, 294), (319, 320), (291, 292), (307, 309), (294, 296), (329, 331), (299, 299), (269, 270), (317, 316), (309, 311), (366, 368)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1213,1218),[1]⟩,
  ⟨(1214,1216),[26]⟩,
  ⟨(1225,1226),[3]⟩,
  ⟨(1233,1239),[8]⟩,
  ⟨(1481,1485),[14]⟩,
  ⟨(1500,1507),[16]⟩,
  ⟨(1510,1517),[7]⟩,
  ⟨(1528,1531),[18]⟩,
  ⟨(1537,1544),[25]⟩,
  ⟨(1615,1622),[6]⟩,
  ⟨(1618,1624),[2]⟩,
  ⟨(1623,1632),[0]⟩,
  ⟨(1805,1810),[22]⟩,
  ⟨(1832,1839),[10]⟩,
  ⟨(1848,1856),[5]⟩,
  ⟨(1909,1915),[19]⟩,
  ⟨(2097,2103),[11]⟩,
  ⟨(2116,2125),[12]⟩,
  ⟨(2119,2127),[9]⟩,
  ⟨(2132,2140),[23]⟩,
  ⟨(2137,2141),[20]⟩,
  ⟨(2174,2178),[28]⟩,
  ⟨(2179,2186),[27]⟩,
  ⟨(2210,2218),[4]⟩,
  ⟨(2428,2440),[24]⟩,
  ⟨(2467,2477),[13]⟩,
  ⟨(2500,2509),[15]⟩,
  ⟨(2508,2515),[21]⟩,
  ⟨(2509,2521),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1504
