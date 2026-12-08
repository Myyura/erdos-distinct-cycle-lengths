module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1632
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(254, 265), (344, 323), (292, 286), (273, 279), (178, 161), (272, 281), (277, 273), (353, 308), (313, 357), (331, 352), (280, 268), (299, 266)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(896,951),[14]⟩,
  ⟨(924,977),[13]⟩,
  ⟨(1088,1128),[2]⟩,
  ⟨(1096,1118),[0]⟩,
  ⟨(1373,1412),[17]⟩,
  ⟨(1399,1408),[7]⟩,
  ⟨(1462,1561),[15]⟩,
  ⟨(1492,1529),[12]⟩,
  ⟨(1646,1674),[23]⟩,
  ⟨(1648,1652),[1]⟩,
  ⟨(1652,1688),[22]⟩,
  ⟨(1653,1657),[3]⟩,
  ⟨(1658,1662),[21]⟩,
  ⟨(1661,1721),[4]⟩,
  ⟨(1671,1697),[5]⟩,
  ⟨(1911,1984),[18]⟩,
  ⟨(1915,1986),[20]⟩,
  ⟨(1919,1926),[9]⟩,
  ⟨(1921,1960),[19]⟩,
  ⟨(1932,1933),[8]⟩,
  ⟨(1934,1983),[10]⟩,
  ⟨(2012,2093),[11]⟩,
  ⟨(2018,2091),[16]⟩,
  ⟨(2184,2246),[24]⟩,
  ⟨(2195,2231),[6]⟩,
  ⟨(2455,2459),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1632
