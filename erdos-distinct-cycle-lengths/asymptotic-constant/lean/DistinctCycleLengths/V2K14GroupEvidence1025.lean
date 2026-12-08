module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1025
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 318), (282, 276), (316, 302), (325, 318), (300, 302), (324, 332), (309, 310), (326, 346), (281, 287), (315, 298), (328, 334), (328, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1208,1237),[3]⟩,
  ⟨(1226,1230),[1]⟩,
  ⟨(1231,1241),[26]⟩,
  ⟨(1234,1235),[8]⟩,
  ⟨(1535,1547),[7]⟩,
  ⟨(1550,1563),[2]⟩,
  ⟨(1560,1569),[0]⟩,
  ⟨(1573,1590),[14]⟩,
  ⟨(1582,1598),[18]⟩,
  ⟨(1587,1627),[25]⟩,
  ⟨(1602,1604),[6]⟩,
  ⟨(1603,1632),[16]⟩,
  ⟨(1838,1853),[22]⟩,
  ⟨(1860,1861),[10]⟩,
  ⟨(1886,1899),[5]⟩,
  ⟨(1902,1903),[19]⟩,
  ⟨(2129,2141),[9]⟩,
  ⟨(2139,2152),[11]⟩,
  ⟨(2157,2189),[23]⟩,
  ⟨(2164,2174),[4]⟩,
  ⟨(2171,2176),[28]⟩,
  ⟨(2176,2192),[20]⟩,
  ⟨(2181,2182),[12, 27]⟩,
  ⟨(2500,2531),[24]⟩,
  ⟨(2510,2514),[15]⟩,
  ⟨(2517,2533),[13]⟩,
  ⟨(2528,2529),[21]⟩,
  ⟨(2572,2588),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1025
