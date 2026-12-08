module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1450
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(328, 327), (272, 274), (283, 285), (319, 316), (284, 284), (349, 349), (286, 284), (336, 334), (267, 268), (320, 320), (335, 333), (323, 320)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1193),[8]⟩,
  ⟨(1206,1209),[26]⟩,
  ⟨(1218,1219),[1]⟩,
  ⟨(1224,1228),[3]⟩,
  ⟨(1480,1483),[7]⟩,
  ⟨(1496,1499),[2]⟩,
  ⟨(1500,1504),[0]⟩,
  ⟨(1582,1586),[18]⟩,
  ⟨(1600,1604),[14]⟩,
  ⟨(1604,1610),[25]⟩,
  ⟨(1606,1613),[6]⟩,
  ⟨(1616,1623),[16]⟩,
  ⟨(1793,1794),[22]⟩,
  ⟨(1838,1844),[10]⟩,
  ⟨(1858,1868),[19]⟩,
  ⟨(1898,1899),[5]⟩,
  ⟨(2044,2046),[9]⟩,
  ⟨(2134,2136),[28]⟩,
  ⟨(2138,2141),[11, 27]⟩,
  ⟨(2146,2149),[20]⟩,
  ⟨(2154,2160),[12]⟩,
  ⟨(2156,2159),[23]⟩,
  ⟨(2158,2162),[4]⟩,
  ⟨(2446,2452),[15]⟩,
  ⟨(2464,2468),[24]⟩,
  ⟨(2508,2519),[21]⟩,
  ⟨(2518,2524),[13]⟩,
  ⟨(2548,2559),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1450
