module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1006
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 308), (294, 282), (331, 337), (360, 364), (261, 271), (325, 320), (240, 242), (344, 346), (338, 344), (272, 261), (310, 336), (268, 260)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1177,1197),[1]⟩,
  ⟨(1193,1194),[26]⟩,
  ⟨(1200,1222),[3]⟩,
  ⟨(1227,1239),[8]⟩,
  ⟨(1412,1418),[0]⟩,
  ⟨(1415,1419),[6]⟩,
  ⟨(1443,1457),[2]⟩,
  ⟨(1581,1595),[7]⟩,
  ⟨(1585,1606),[25]⟩,
  ⟨(1600,1637),[16]⟩,
  ⟨(1616,1619),[18]⟩,
  ⟨(1620,1635),[14]⟩,
  ⟨(1744,1745),[19]⟩,
  ⟨(1811,1833),[5]⟩,
  ⟨(1871,1872),[22]⟩,
  ⟨(1882,1894),[10]⟩,
  ⟨(1944,1972),[4]⟩,
  ⟨(2106,2138),[12]⟩,
  ⟨(2121,2141),[11]⟩,
  ⟨(2126,2127),[27]⟩,
  ⟨(2131,2142),[23]⟩,
  ⟨(2134,2176),[9]⟩,
  ⟨(2157,2166),[28]⟩,
  ⟨(2172,2197),[20]⟩,
  ⟨(2399,2400),[21]⟩,
  ⟨(2422,2423),[15]⟩,
  ⟨(2461,2504),[24]⟩,
  ⟨(2490,2513),[17]⟩,
  ⟨(2516,2530),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1006
