module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3065
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(334, 344), (339, 344), (120, 132), (263, 277), (280, 260), (330, 342), (332, 344), (284, 288), (295, 298), (280, 248), (263, 267), (284, 288)]
def word : Nat → Nat := fun i => (masks0_104[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(946,974),[0]⟩,
  ⟨(957,976),[14]⟩,
  ⟨(1101,1122),[13]⟩,
  ⟨(1122,1123),[21]⟩,
  ⟨(1329,1345),[3]⟩,
  ⟨(1332,1345),[1]⟩,
  ⟨(1499,1500),[12]⟩,
  ⟨(1511,1523),[7]⟩,
  ⟨(1605,1660),[8]⟩,
  ⟨(1611,1631),[4]⟩,
  ⟨(1611,1633),[15]⟩,
  ⟨(1618,1633),[17]⟩,
  ⟨(1618,1635),[2]⟩,
  ⟨(1626,1646),[10]⟩,
  ⟨(1628,1654),[20]⟩,
  ⟨(1891,1950),[9]⟩,
  ⟨(1894,1948),[22]⟩,
  ⟨(1897,1923),[16]⟩,
  ⟨(1900,1919),[18]⟩,
  ⟨(1912,1928),[11]⟩,
  ⟨(1914,1925),[24]⟩,
  ⟨(2026,2032),[19]⟩,
  ⟨(2028,2043),[6]⟩,
  ⟨(2180,2238),[23]⟩,
  ⟨(2200,2207),[25]⟩,
  ⟨(2421,2426),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3065
