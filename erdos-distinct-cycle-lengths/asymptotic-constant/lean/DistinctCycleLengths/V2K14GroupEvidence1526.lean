module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1526
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(136, 137), (325, 321), (329, 353), (335, 359), (373, 362), (277, 274), (291, 291), (296, 277), (273, 268), (283, 281), (265, 265), (275, 274)]
def word : Nat → Nat := fun i => (masks0_70[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(919,939),[1]⟩,
  ⟨(981,989),[7]⟩,
  ⟨(1100,1127),[24]⟩,
  ⟨(1111,1116),[5]⟩,
  ⟨(1368,1386),[0]⟩,
  ⟨(1387,1417),[12]⟩,
  ⟨(1505,1520),[3]⟩,
  ⟨(1553,1562),[17]⟩,
  ⟨(1621,1633),[8]⟩,
  ⟨(1648,1650),[14]⟩,
  ⟨(1649,1652),[16]⟩,
  ⟨(1649,1677),[22]⟩,
  ⟨(1655,1665),[2]⟩,
  ⟨(1687,1698),[4]⟩,
  ⟨(1688,1698),[19]⟩,
  ⟨(1890,1930),[9]⟩,
  ⟨(1920,1963),[23]⟩,
  ⟨(1921,1946),[18]⟩,
  ⟨(1921,1959),[21]⟩,
  ⟨(1922,1963),[10]⟩,
  ⟨(1931,1948),[6]⟩,
  ⟨(2058,2066),[20]⟩,
  ⟨(2102,2112),[15]⟩,
  ⟨(2183,2196),[11]⟩,
  ⟨(2217,2232),[25]⟩,
  ⟨(2501,2511),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1526
