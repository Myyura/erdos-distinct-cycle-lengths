module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R946
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 304), (343, 343), (307, 307), (252, 252), (302, 303), (278, 278), (298, 299), (308, 308), (328, 329), (279, 279), (251, 252), (288, 289)]
def word : Nat → Nat := fun i => (masks0_99[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1163,1164),[18]⟩,
  ⟨(1175,1178),[24]⟩,
  ⟨(1177,1178),[3]⟩,
  ⟨(1179,1180),[1]⟩,
  ⟨(1180,1183),[7]⟩,
  ⟨(1200,1203),[0]⟩,
  ⟨(1650,1653),[6]⟩,
  ⟨(1670,1672),[5]⟩,
  ⟨(1699,1703),[17]⟩,
  ⟨(1719,1722),[16]⟩,
  ⟨(1722,1726),[13]⟩,
  ⟨(1747,1749),[25]⟩,
  ⟨(1765,1769),[2]⟩,
  ⟨(1771,1773),[4]⟩,
  ⟨(1776,1780),[8]⟩,
  ⟨(1782,1784),[14]⟩,
  ⟨(1786,1788),[19]⟩,
  ⟨(1799,1803),[23]⟩,
  ⟨(1843,1846),[11]⟩,
  ⟨(1852,1854),[22]⟩,
  ⟨(1853,1857),[10]⟩,
  ⟨(1862,1865),[21]⟩,
  ⟨(2341,2346),[9]⟩,
  ⟨(2343,2346),[26]⟩,
  ⟨(2346,2351),[12]⟩,
  ⟨(2370,2373),[27]⟩,
  ⟨(2372,2377),[20]⟩,
  ⟨(2376,2379),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R946
