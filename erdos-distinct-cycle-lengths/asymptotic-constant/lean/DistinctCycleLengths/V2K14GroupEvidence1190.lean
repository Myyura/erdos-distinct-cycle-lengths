module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1190
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(150, 150), (357, 334), (345, 370), (333, 309), (321, 345), (300, 288), (288, 300), (276, 277), (276, 277), (276, 277), (252, 253), (276, 277)]
def word : Nat → Nat := fun i => (masks0_66[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(930,931),[14]⟩,
  ⟨(954,957),[1]⟩,
  ⟨(1104,1108),[24]⟩,
  ⟨(1116,1118),[2]⟩,
  ⟨(1392,1406),[7]⟩,
  ⟨(1394,1404),[3]⟩,
  ⟨(1482,1485),[12]⟩,
  ⟨(1566,1569),[0]⟩,
  ⟨(1623,1656),[9]⟩,
  ⟨(1635,1692),[8, 15]⟩,
  ⟨(1644,1683),[5]⟩,
  ⟨(1656,1719),[4, 19]⟩,
  ⟨(1668,1672),[25]⟩,
  ⟨(1920,1936),[6, 21]⟩,
  ⟨(1924,1932),[10, 17]⟩,
  ⟨(1944,1960),[16]⟩,
  ⟨(1948,1956),[20]⟩,
  ⟨(2046,2049),[13]⟩,
  ⟨(2118,2123),[23]⟩,
  ⟨(2177,2208),[18]⟩,
  ⟨(2196,2237),[22]⟩,
  ⟨(2496,2500),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1190
