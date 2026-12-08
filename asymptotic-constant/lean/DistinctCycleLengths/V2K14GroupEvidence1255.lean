module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1255
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 271), (356, 305), (278, 262), (278, 274), (167, 159), (286, 271), (288, 284), (350, 316), (323, 383), (318, 360), (254, 269), (302, 302)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(892,958),[14]⟩,
  ⟨(895,1012),[13]⟩,
  ⟨(1109,1110),[0]⟩,
  ⟨(1126,1130),[2]⟩,
  ⟨(1380,1410),[7]⟩,
  ⟨(1393,1401),[17]⟩,
  ⟨(1459,1564),[15]⟩,
  ⟨(1517,1600),[12]⟩,
  ⟨(1626,1659),[5]⟩,
  ⟨(1631,1636),[1]⟩,
  ⟨(1653,1659),[3]⟩,
  ⟨(1656,1662),[21]⟩,
  ⟨(1660,1685),[23]⟩,
  ⟨(1672,1709),[4]⟩,
  ⟨(1705,1706),[22]⟩,
  ⟨(1905,1908),[19]⟩,
  ⟨(1918,1945),[9]⟩,
  ⟨(1951,1955),[20]⟩,
  ⟨(1954,1955),[18]⟩,
  ⟨(1964,1965),[8]⟩,
  ⟨(1964,1968),[10]⟩,
  ⟨(1981,2090),[16]⟩,
  ⟨(2023,2105),[11]⟩,
  ⟨(2211,2213),[6]⟩,
  ⟨(2214,2246),[24]⟩,
  ⟨(2455,2477),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1255
