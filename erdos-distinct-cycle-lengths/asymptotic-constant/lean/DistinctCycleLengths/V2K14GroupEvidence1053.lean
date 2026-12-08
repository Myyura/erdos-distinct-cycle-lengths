module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1053
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (326, 323), (342, 343), (344, 354), (368, 363), (275, 275), (287, 287), (277, 268), (281, 278), (277, 278), (265, 266), (275, 276)]
def word : Nat → Nat := fun i => (masks0_66[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(932,933),[1]⟩,
  ⟨(985,989),[14]⟩,
  ⟨(1100,1110),[24]⟩,
  ⟨(1102,1104),[2]⟩,
  ⟨(1377,1384),[3]⟩,
  ⟨(1392,1400),[7]⟩,
  ⟨(1504,1505),[0]⟩,
  ⟨(1545,1549),[12]⟩,
  ⟨(1636,1637),[15]⟩,
  ⟨(1639,1644),[8]⟩,
  ⟨(1641,1646),[9]⟩,
  ⟨(1652,1662),[25]⟩,
  ⟨(1663,1665),[5]⟩,
  ⟨(1677,1693),[19]⟩,
  ⟨(1685,1687),[4]⟩,
  ⟨(1918,1922),[17]⟩,
  ⟨(1920,1930),[10]⟩,
  ⟨(1921,1940),[20]⟩,
  ⟨(1923,1942),[21]⟩,
  ⟨(1931,1936),[6]⟩,
  ⟨(1940,1944),[16]⟩,
  ⟨(2052,2065),[23]⟩,
  ⟨(2097,2101),[13]⟩,
  ⟨(2189,2190),[18]⟩,
  ⟨(2207,2221),[22]⟩,
  ⟨(2500,2501),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1053
