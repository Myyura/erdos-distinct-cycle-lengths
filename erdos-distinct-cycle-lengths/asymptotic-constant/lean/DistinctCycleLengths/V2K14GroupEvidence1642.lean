module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1642
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(149, 149), (335, 336), (346, 344), (346, 349), (367, 350), (268, 279), (298, 284), (272, 272), (256, 246), (292, 287), (254, 253), (287, 287)]
def word : Nat → Nat := fun i => (masks0_70[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(933,935),[1]⟩,
  ⟨(945,969),[7]⟩,
  ⟨(1092,1107),[24]⟩,
  ⟨(1103,1112),[5]⟩,
  ⟨(1398,1411),[12]⟩,
  ⟨(1401,1406),[0]⟩,
  ⟨(1530,1539),[3]⟩,
  ⟨(1545,1564),[17]⟩,
  ⟨(1621,1635),[22]⟩,
  ⟨(1641,1646),[8]⟩,
  ⟨(1643,1654),[14]⟩,
  ⟨(1645,1688),[19]⟩,
  ⟨(1662,1671),[2]⟩,
  ⟨(1662,1672),[16]⟩,
  ⟨(1701,1739),[4]⟩,
  ⟨(1890,1931),[21]⟩,
  ⟨(1906,1907),[9]⟩,
  ⟨(1919,1939),[23]⟩,
  ⟨(1927,1933),[18]⟩,
  ⟨(1946,1974),[10]⟩,
  ⟨(1946,1982),[6]⟩,
  ⟨(2048,2062),[20]⟩,
  ⟨(2074,2092),[15]⟩,
  ⟨(2180,2204),[25]⟩,
  ⟨(2191,2217),[11]⟩,
  ⟨(2501,2519),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1642
