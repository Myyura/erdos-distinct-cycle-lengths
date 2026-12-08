module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1040
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (345, 370), (345, 370), (345, 321), (345, 321), (300, 300), (288, 288), (276, 277), (276, 277), (276, 277), (252, 253), (276, 277)]
def word : Nat → Nat := fun i => (masks0_66[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(919,966),[14]⟩,
  ⟨(942,993),[1]⟩,
  ⟨(1104,1108),[24]⟩,
  ⟨(1116,1118),[2]⟩,
  ⟨(1392,1394),[7]⟩,
  ⟨(1404,1406),[3]⟩,
  ⟨(1473,1518),[12]⟩,
  ⟨(1554,1605),[0]⟩,
  ⟨(1644,1647),[9]⟩,
  ⟨(1656,1659),[5]⟩,
  ⟨(1668,1671),[4, 19]⟩,
  ⟨(1668,1672),[25]⟩,
  ⟨(1680,1683),[8, 15]⟩,
  ⟨(1920,1924),[6, 21]⟩,
  ⟨(1932,1936),[10, 17]⟩,
  ⟨(1944,1948),[16]⟩,
  ⟨(1956,1960),[20]⟩,
  ⟨(2037,2082),[13]⟩,
  ⟨(2106,2159),[23]⟩,
  ⟨(2196,2201),[18]⟩,
  ⟨(2208,2213),[22]⟩,
  ⟨(2520,2524),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1040
