module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1122
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 271), (322, 343), (277, 275), (277, 275), (137, 135), (277, 275), (289, 287), (346, 343), (346, 367), (370, 367), (263, 259), (287, 283)]
def word : Nat → Nat := fun i => (masks0_106[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(943,957),[14]⟩,
  ⟨(979,993),[13]⟩,
  ⟨(1104,1116),[0, 2]⟩,
  ⟨(1383,1395),[3]⟩,
  ⟨(1395,1407),[21]⟩,
  ⟨(1509,1519),[15]⟩,
  ⟨(1569,1579),[12]⟩,
  ⟨(1622,1654),[9]⟩,
  ⟨(1642,1658),[1]⟩,
  ⟨(1646,1678),[7]⟩,
  ⟨(1658,1690),[8]⟩,
  ⟨(1666,1682),[17, 19]⟩,
  ⟨(1678,1694),[18]⟩,
  ⟨(1921,1925),[23]⟩,
  ⟨(1933,1937),[5, 24]⟩,
  ⟨(1945,1949),[4, 6]⟩,
  ⟨(1957,1961),[22]⟩,
  ⟨(2051,2057),[16]⟩,
  ⟨(2111,2117),[11]⟩,
  ⟨(2184,2208),[10]⟩,
  ⟨(2220,2244),[20]⟩,
  ⟨(2504,2532),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1122
