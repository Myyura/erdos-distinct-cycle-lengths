module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R556
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 275), (298, 299), (315, 315), (305, 307), (274, 275), (274, 275), (298, 299), (307, 307), (252, 252), (277, 275), (292, 291), (338, 338)]
def word : Nat → Nat := fun i => (masks0_97[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1123,1124),[3]⟩,
  ⟨(1139,1141),[7]⟩,
  ⟨(1148,1150),[20]⟩,
  ⟨(1169,1172),[1]⟩,
  ⟨(1195,1196),[22]⟩,
  ⟨(1232,1235),[0]⟩,
  ⟨(1666,1667),[10]⟩,
  ⟨(1714,1715),[23]⟩,
  ⟨(1719,1722),[16]⟩,
  ⟨(1720,1722),[11]⟩,
  ⟨(1730,1731),[13]⟩,
  ⟨(1735,1738),[18]⟩,
  ⟨(1739,1741),[26]⟩,
  ⟨(1741,1746),[8]⟩,
  ⟨(1744,1746),[5]⟩,
  ⟨(1751,1755),[21]⟩,
  ⟨(1756,1762),[14]⟩,
  ⟨(1768,1770),[24]⟩,
  ⟨(1791,1793),[2]⟩,
  ⟨(1807,1809),[4]⟩,
  ⟨(1817,1818),[6]⟩,
  ⟨(1830,1833),[15]⟩,
  ⟨(2287,2289),[12]⟩,
  ⟨(2300,2304),[9]⟩,
  ⟨(2326,2329),[25]⟩,
  ⟨(2343,2344),[27]⟩,
  ⟨(2357,2359),[19]⟩,
  ⟨(2403,2407),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R556
