module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1426
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 271), (356, 305), (278, 262), (278, 274), (167, 159), (288, 284), (286, 271), (350, 316), (323, 383), (318, 360), (254, 269), (302, 302)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(892,958),[14]⟩,
  ⟨(895,1012),[13]⟩,
  ⟨(1109,1110),[0]⟩,
  ⟨(1126,1130),[2]⟩,
  ⟨(1370,1407),[3]⟩,
  ⟨(1403,1404),[21]⟩,
  ⟨(1459,1564),[15]⟩,
  ⟨(1517,1600),[12]⟩,
  ⟨(1631,1636),[1]⟩,
  ⟨(1649,1653),[19]⟩,
  ⟨(1652,1653),[17]⟩,
  ⟨(1662,1663),[7]⟩,
  ⟨(1662,1666),[9]⟩,
  ⟨(1682,1712),[8]⟩,
  ⟨(1695,1703),[18]⟩,
  ⟨(1909,1911),[5]⟩,
  ⟨(1912,1944),[23]⟩,
  ⟨(1928,1961),[6]⟩,
  ⟨(1955,1961),[4]⟩,
  ⟨(1958,1964),[22]⟩,
  ⟨(1962,1987),[24]⟩,
  ⟨(1981,2090),[16]⟩,
  ⟨(2023,2105),[11]⟩,
  ⟨(2207,2210),[20]⟩,
  ⟨(2220,2247),[10]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1426
