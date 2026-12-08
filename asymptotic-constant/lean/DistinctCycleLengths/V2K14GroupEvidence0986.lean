module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R986
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(263, 259), (346, 343), (277, 275), (289, 287), (149, 171), (277, 275), (277, 275), (358, 343), (322, 319), (310, 331), (275, 271), (287, 283)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(907,921),[13]⟩,
  ⟨(945,967),[14]⟩,
  ⟨(1104,1116),[0, 2]⟩,
  ⟨(1371,1383),[7]⟩,
  ⟨(1383,1407),[17]⟩,
  ⟨(1473,1483),[12]⟩,
  ⟨(1531,1557),[15]⟩,
  ⟨(1634,1666),[3, 5]⟩,
  ⟨(1642,1646),[21]⟩,
  ⟨(1642,1658),[1]⟩,
  ⟨(1646,1678),[4]⟩,
  ⟨(1666,1670),[23]⟩,
  ⟨(1678,1682),[22]⟩,
  ⟨(1909,1925),[19]⟩,
  ⟨(1921,1925),[9]⟩,
  ⟨(1921,1937),[18]⟩,
  ⟨(1933,1937),[8, 10]⟩,
  ⟨(1945,1961),[20]⟩,
  ⟨(2015,2021),[11]⟩,
  ⟨(2069,2099),[16]⟩,
  ⟨(2196,2208),[24]⟩,
  ⟨(2196,2220),[6]⟩,
  ⟨(2448,2456),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R986
