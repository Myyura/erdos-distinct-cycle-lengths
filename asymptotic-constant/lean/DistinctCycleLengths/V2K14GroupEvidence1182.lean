module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1182
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 304), (296, 310), (326, 324), (275, 258), (268, 270), (314, 336), (326, 333), (276, 266), (344, 350), (241, 250), (332, 334), (346, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1177,1220),[3]⟩,
  ⟨(1187,1199),[26]⟩,
  ⟨(1206,1233),[8]⟩,
  ⟨(1213,1218),[1]⟩,
  ⟨(1402,1435),[18]⟩,
  ⟨(1464,1465),[16]⟩,
  ⟨(1474,1478),[14]⟩,
  ⟨(1559,1581),[6]⟩,
  ⟨(1559,1583),[0]⟩,
  ⟨(1569,1588),[7]⟩,
  ⟨(1612,1614),[25]⟩,
  ⟨(1626,1629),[2]⟩,
  ⟨(1705,1732),[19]⟩,
  ⟨(1798,1818),[5]⟩,
  ⟨(1882,1919),[22]⟩,
  ⟨(1884,1910),[10]⟩,
  ⟨(2012,2014),[20]⟩,
  ⟨(2092,2118),[27]⟩,
  ⟨(2100,2131),[12]⟩,
  ⟨(2108,2131),[4]⟩,
  ⟨(2113,2141),[11]⟩,
  ⟨(2161,2162),[28]⟩,
  ⟨(2161,2164),[23]⟩,
  ⟨(2167,2179),[9]⟩,
  ⟨(2383,2409),[21]⟩,
  ⟨(2425,2427),[15]⟩,
  ⟨(2483,2512),[17]⟩,
  ⟨(2484,2495),[13]⟩,
  ⟨(2503,2517),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1182
