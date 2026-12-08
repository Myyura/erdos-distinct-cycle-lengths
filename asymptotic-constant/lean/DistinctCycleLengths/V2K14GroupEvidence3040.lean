module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3040
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 144), (363, 320), (363, 320), (2, 42), (268, 272), (268, 272), (322, 362), (313, 353), (284, 288), (268, 272), (268, 272), (296, 288), (284, 288)]
def word : Nat → Nat := fun i => (masks0_113[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(919,1003),[14]⟩,
  ⟨(928,1010),[0]⟩,
  ⟨(1116,1120),[2, 25]⟩,
  ⟨(1356,1403),[3]⟩,
  ⟨(1365,1412),[7]⟩,
  ⟨(1467,1547),[13]⟩,
  ⟨(1472,1558),[1]⟩,
  ⟨(1640,1664),[24]⟩,
  ⟨(1640,1691),[4, 19]⟩,
  ⟨(1649,1700),[8, 15]⟩,
  ⟨(1652,1691),[5]⟩,
  ⟨(1661,1700),[9]⟩,
  ⟨(1924,1979),[20]⟩,
  ⟨(1933,1988),[16]⟩,
  ⟨(1936,1979),[6, 21]⟩,
  ⟨(1945,1988),[10, 17]⟩,
  ⟨(1991,2091),[12]⟩,
  ⟨(2016,2082),[23]⟩,
  ⟨(2220,2267),[22]⟩,
  ⟨(2229,2276),[18]⟩,
  ⟨(2433,2443),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3040
