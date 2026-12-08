module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R981
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 271), (276, 285), (338, 352), (276, 280), (281, 275), (168, 120), (276, 280), (324, 340), (276, 276), (276, 276), (312, 345), (336, 371)]
def word : Nat → Nat := fun i => (masks0_108[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(924,992),[6]⟩,
  ⟨(938,963),[14]⟩,
  ⟨(1104,1112),[7]⟩,
  ⟨(1107,1109),[11]⟩,
  ⟨(1375,1377),[1]⟩,
  ⟨(1380,1391),[15]⟩,
  ⟨(1481,1547),[10]⟩,
  ⟨(1490,1533),[21]⟩,
  ⟨(1632,1641),[20]⟩,
  ⟨(1636,1637),[16, 23]⟩,
  ⟨(1661,1667),[3]⟩,
  ⟨(1670,1674),[0]⟩,
  ⟨(1670,1684),[8]⟩,
  ⟨(1675,1679),[4]⟩,
  ⟨(1919,1927),[9]⟩,
  ⟨(1922,1924),[5]⟩,
  ⟨(1922,1934),[13]⟩,
  ⟨(1932,1943),[22]⟩,
  ⟨(1937,1938),[19, 24]⟩,
  ⟨(2033,2107),[2]⟩,
  ⟨(2047,2088),[18]⟩,
  ⟨(2184,2193),[25]⟩,
  ⟨(2221,2227),[12]⟩,
  ⟨(2419,2528),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R981
