module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1645
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(256, 253), (331, 330), (331, 329), (333, 335), (339, 339), (335, 337), (336, 333), (257, 256), (332, 333), (257, 258), (337, 336), (256, 252)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1173,1182),[0]⟩,
  ⟨(1174,1177),[15]⟩,
  ⟨(1179,1186),[6]⟩,
  ⟨(1181,1184),[26]⟩,
  ⟨(1581,1587),[22]⟩,
  ⟨(1583,1588),[7]⟩,
  ⟨(1584,1590),[2]⟩,
  ⟨(1587,1590),[3]⟩,
  ⟨(1592,1596),[8]⟩,
  ⟨(1595,1598),[1]⟩,
  ⟨(1598,1601),[13]⟩,
  ⟨(1601,1603),[17]⟩,
  ⟨(1841,1847),[16]⟩,
  ⟨(1844,1846),[11]⟩,
  ⟨(1847,1853),[25]⟩,
  ⟨(1848,1856),[5]⟩,
  ⟨(2094,2101),[28]⟩,
  ⟨(2096,2102),[14]⟩,
  ⟨(2096,2107),[23]⟩,
  ⟨(2098,2105),[18]⟩,
  ⟨(2101,2105),[19]⟩,
  ⟨(2102,2110),[4]⟩,
  ⟨(2105,2109),[27]⟩,
  ⟨(2110,2113),[20]⟩,
  ⟨(2509,2516),[10]⟩,
  ⟨(2513,2514),[12]⟩,
  ⟨(2516,2521),[21]⟩,
  ⟨(2516,2523),[24]⟩,
  ⟨(2672,2674),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1645
