module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1038
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (345, 370), (345, 370), (345, 321), (345, 321), (288, 288), (288, 288), (278, 277), (276, 277), (276, 277), (254, 255), (277, 277)]
def word : Nat → Nat := fun i => (masks0_66[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(919,968),[14]⟩,
  ⟨(944,995),[1]⟩,
  ⟨(1107,1108),[2, 24]⟩,
  ⟨(1392,1394),[3, 7]⟩,
  ⟨(1473,1519),[12]⟩,
  ⟨(1543,1593),[0]⟩,
  ⟨(1646,1649),[5, 9]⟩,
  ⟨(1660,1662),[25]⟩,
  ⟨(1669,1671),[4, 8]⟩,
  ⟨(1670,1671),[15, 19]⟩,
  ⟨(1923,1926),[6, 10]⟩,
  ⟨(1924,1926),[17, 21]⟩,
  ⟨(1947,1948),[16, 20]⟩,
  ⟨(2027,2072),[13]⟩,
  ⟨(2096,2147),[23]⟩,
  ⟨(2201,2203),[18, 22]⟩,
  ⟨(2508,2512),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1038
