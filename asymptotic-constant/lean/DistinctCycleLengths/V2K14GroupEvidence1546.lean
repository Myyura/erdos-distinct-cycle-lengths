module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1546
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 282), (301, 300), (295, 296), (330, 326), (290, 282), (354, 345), (340, 355), (330, 316), (277, 275), (278, 260), (318, 312), (333, 354)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1186),[1]⟩,
  ⟨(1201,1228),[3]⟩,
  ⟨(1206,1225),[26]⟩,
  ⟨(1230,1237),[8]⟩,
  ⟨(1480,1510),[18]⟩,
  ⟨(1519,1534),[7]⟩,
  ⟨(1535,1569),[0]⟩,
  ⟨(1569,1592),[14]⟩,
  ⟨(1581,1622),[16]⟩,
  ⟨(1587,1617),[2]⟩,
  ⟨(1602,1612),[25]⟩,
  ⟨(1623,1626),[6]⟩,
  ⟨(1777,1812),[5]⟩,
  ⟨(1836,1849),[10]⟩,
  ⟨(1887,1897),[22]⟩,
  ⟨(1893,1901),[19]⟩,
  ⟨(2065,2080),[27]⟩,
  ⟨(2092,2142),[20]⟩,
  ⟨(2113,2132),[28]⟩,
  ⟨(2143,2157),[11]⟩,
  ⟨(2146,2151),[9]⟩,
  ⟨(2154,2162),[23]⟩,
  ⟨(2155,2187),[12]⟩,
  ⟨(2173,2178),[4]⟩,
  ⟨(2450,2462),[13]⟩,
  ⟨(2463,2481),[24]⟩,
  ⟨(2505,2507),[21]⟩,
  ⟨(2573,2574),[15]⟩,
  ⟨(2577,2586),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1546
