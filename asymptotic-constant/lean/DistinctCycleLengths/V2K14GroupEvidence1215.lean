module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1215
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 302), (320, 328), (308, 307), (272, 288), (265, 251), (300, 307), (324, 324), (316, 300), (334, 339), (240, 240), (314, 312), (358, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1182),[3]⟩,
  ⟨(1193,1203),[1]⟩,
  ⟨(1203,1214),[26]⟩,
  ⟨(1229,1230),[8]⟩,
  ⟨(1437,1440),[18]⟩,
  ⟨(1458,1467),[16]⟩,
  ⟨(1512,1525),[14]⟩,
  ⟨(1535,1536),[6]⟩,
  ⟨(1536,1559),[0]⟩,
  ⟨(1542,1560),[7]⟩,
  ⟨(1610,1622),[25]⟩,
  ⟨(1623,1624),[2]⟩,
  ⟨(1719,1731),[5]⟩,
  ⟨(1755,1775),[19]⟩,
  ⟨(1902,1905),[22]⟩,
  ⟨(1902,1921),[10]⟩,
  ⟨(2026,2035),[20]⟩,
  ⟨(2049,2061),[12]⟩,
  ⟨(2091,2125),[27]⟩,
  ⟨(2094,2128),[11]⟩,
  ⟨(2104,2111),[4]⟩,
  ⟨(2137,2149),[9]⟩,
  ⟨(2178,2190),[28]⟩,
  ⟨(2179,2197),[23]⟩,
  ⟨(2430,2447),[13]⟩,
  ⟨(2442,2465),[24]⟩,
  ⟨(2446,2448),[21]⟩,
  ⟨(2457,2463),[15]⟩,
  ⟨(2492,2496),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1215
