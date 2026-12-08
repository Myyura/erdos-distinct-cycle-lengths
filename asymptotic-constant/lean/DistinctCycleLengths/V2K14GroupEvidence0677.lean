module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R677
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 338), (255, 257), (333, 331), (328, 329), (265, 268), (325, 323), (330, 330), (331, 335), (274, 270), (270, 268), (317, 315), (333, 331)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1175,1178),[1]⟩,
  ⟨(1179,1183),[3]⟩,
  ⟨(1198,1200),[8]⟩,
  ⟨(1203,1205),[26]⟩,
  ⟨(1564,1568),[2]⟩,
  ⟨(1566,1570),[16]⟩,
  ⟨(1567,1575),[6]⟩,
  ⟨(1574,1580),[25]⟩,
  ⟨(1577,1582),[14]⟩,
  ⟨(1598,1599),[0]⟩,
  ⟨(1598,1603),[7]⟩,
  ⟨(1600,1601),[18]⟩,
  ⟨(1840,1845),[10]⟩,
  ⟨(1843,1848),[5]⟩,
  ⟨(1846,1848),[22]⟩,
  ⟨(1857,1861),[19]⟩,
  ⟨(2099,2103),[20]⟩,
  ⟨(2100,2102),[9]⟩,
  ⟨(2103,2109),[12]⟩,
  ⟨(2107,2113),[28]⟩,
  ⟨(2115,2116),[4]⟩,
  ⟨(2115,2120),[11]⟩,
  ⟨(2121,2122),[23]⟩,
  ⟨(2141,2144),[27]⟩,
  ⟨(2500,2504),[15]⟩,
  ⟨(2502,2503),[21]⟩,
  ⟨(2505,2518),[13]⟩,
  ⟨(2510,2513),[24]⟩,
  ⟨(2632,2635),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R677
