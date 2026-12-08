module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R63
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(139, 140), (147, 148), (141, 142), (131, 132), (159, 160), (161, 162), (155, 156), (151, 152), (155, 156), (151, 152), (163, 164), (171, 172)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1208),[3]⟩,
  ⟨(1216,1224),[1]⟩,
  ⟨(1224,1232),[26]⟩,
  ⟨(1232,1240),[8]⟩,
  ⟨(1426,1436),[18]⟩,
  ⟨(1442,1452),[7]⟩,
  ⟨(1458,1468),[14]⟩,
  ⟨(1530,1540),[0, 16]⟩,
  ⟨(1554,1564),[2]⟩,
  ⟨(1602,1612),[6, 25]⟩,
  ⟨(1812,1824),[10]⟩,
  ⟨(1820,1832),[22]⟩,
  ⟨(1828,1840),[5]⟩,
  ⟨(1836,1848),[19]⟩,
  ⟨(2078,2092),[11]⟩,
  ⟨(2086,2100),[20]⟩,
  ⟨(2102,2116),[9]⟩,
  ⟨(2134,2148),[27]⟩,
  ⟨(2150,2164),[12]⟩,
  ⟨(2158,2172),[28]⟩,
  ⟨(2166,2180),[4, 23]⟩,
  ⟨(2416,2432),[21]⟩,
  ⟨(2424,2440),[13, 17]⟩,
  ⟨(2432,2448),[15]⟩,
  ⟨(2448,2464),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R63
