module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1655
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(255, 270), (359, 305), (279, 264), (278, 274), (167, 157), (287, 280), (287, 269), (356, 313), (326, 381), (322, 359), (252, 266), (304, 305)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(888,970),[14]⟩,
  ⟨(900,1006),[13]⟩,
  ⟨(1113,1116),[0]⟩,
  ⟨(1120,1130),[2]⟩,
  ⟨(1365,1414),[3]⟩,
  ⟨(1394,1414),[21]⟩,
  ⟨(1461,1576),[15]⟩,
  ⟨(1526,1594),[12]⟩,
  ⟨(1623,1638),[1]⟩,
  ⟨(1638,1662),[19]⟩,
  ⟨(1643,1666),[17]⟩,
  ⟨(1653,1670),[9]⟩,
  ⟨(1656,1672),[7]⟩,
  ⟨(1681,1722),[8]⟩,
  ⟨(1688,1714),[18]⟩,
  ⟨(1900,1920),[5]⟩,
  ⟨(1922,1931),[23]⟩,
  ⟨(1925,1970),[6]⟩,
  ⟨(1950,1972),[4]⟩,
  ⟨(1959,1974),[22]⟩,
  ⟨(1970,1976),[24]⟩,
  ⟨(1971,2098),[16]⟩,
  ⟨(2034,2097),[11]⟩,
  ⟨(2203,2222),[20]⟩,
  ⟨(2228,2238),[10]⟩,
  ⟨(2445,2494),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1655
