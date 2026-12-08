module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1454
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(149, 150), (355, 331), (343, 370), (332, 308), (316, 341), (299, 287), (289, 299), (275, 276), (273, 276), (275, 276), (247, 251), (275, 275)]
def word : Nat → Nat := fun i => (masks0_66[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(923,925),[14]⟩,
  ⟨(945,952),[1]⟩,
  ⟨(1098,1103),[24]⟩,
  ⟨(1110,1112),[2]⟩,
  ⟨(1385,1394),[3]⟩,
  ⟨(1386,1403),[7]⟩,
  ⟨(1471,1476),[12]⟩,
  ⟨(1561,1562),[0]⟩,
  ⟨(1615,1645),[9]⟩,
  ⟨(1627,1683),[8]⟩,
  ⟨(1628,1685),[15]⟩,
  ⟨(1629,1675),[5]⟩,
  ⟨(1645,1712),[19]⟩,
  ⟨(1647,1711),[4]⟩,
  ⟨(1658,1665),[25]⟩,
  ⟨(1904,1924),[21]⟩,
  ⟨(1906,1923),[6]⟩,
  ⟨(1917,1918),[10]⟩,
  ⟨(1918,1920),[17]⟩,
  ⟨(1936,1942),[20]⟩,
  ⟨(1938,1954),[16]⟩,
  ⟨(2031,2038),[13]⟩,
  ⟨(2109,2115),[23]⟩,
  ⟨(2166,2197),[18]⟩,
  ⟨(2177,2226),[22]⟩,
  ⟨(2482,2488),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1454
