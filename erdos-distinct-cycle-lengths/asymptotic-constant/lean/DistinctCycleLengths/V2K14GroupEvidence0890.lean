module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R890
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 317), (311, 312), (313, 314), (252, 253), (250, 250), (307, 307), (283, 284), (329, 329), (342, 342), (269, 270), (308, 308), (254, 254)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1127,1129),[7]⟩,
  ⟨(1134,1135),[0]⟩,
  ⟨(1188,1190),[1]⟩,
  ⟨(1194,1195),[26]⟩,
  ⟨(1200,1203),[3]⟩,
  ⟨(1227,1228),[16]⟩,
  ⟨(1637,1640),[18]⟩,
  ⟨(1640,1642),[6]⟩,
  ⟨(1688,1691),[2]⟩,
  ⟨(1708,1710),[4]⟩,
  ⟨(1761,1764),[8]⟩,
  ⟨(1763,1765),[13]⟩,
  ⟨(1763,1767),[17]⟩,
  ⟨(1766,1769),[5]⟩,
  ⟨(1788,1789),[23]⟩,
  ⟨(1799,1802),[14]⟩,
  ⟨(1811,1813),[9]⟩,
  ⟨(1811,1814),[10]⟩,
  ⟨(1813,1817),[19]⟩,
  ⟨(1820,1822),[25]⟩,
  ⟨(1856,1857),[21]⟩,
  ⟨(1856,1858),[22]⟩,
  ⟨(2299,2303),[15]⟩,
  ⟨(2321,2324),[20]⟩,
  ⟨(2335,2339),[11]⟩,
  ⟨(2374,2378),[27]⟩,
  ⟨(2389,2392),[12]⟩,
  ⟨(2422,2424),[24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R890
