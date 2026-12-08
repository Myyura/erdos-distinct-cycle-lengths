module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1299
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 284), (287, 288), (295, 296), (295, 296), (295, 296), (259, 248), (295, 296), (308, 314), (259, 260), (295, 296), (295, 296), (291, 290)]
def word : Nat → Nat := fun i => (masks0_84[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1127,1136),[6]⟩,
  ⟨(1128,1136),[3]⟩,
  ⟨(1140,1142),[11]⟩,
  ⟨(1148,1153),[17]⟩,
  ⟨(1168,1182),[14]⟩,
  ⟨(1180,1184),[1]⟩,
  ⟨(1672,1673),[10]⟩,
  ⟨(1678,1686),[7]⟩,
  ⟨(1702,1705),[0, 2]⟩,
  ⟨(1710,1711),[25, 26]⟩,
  ⟨(1717,1728),[8]⟩,
  ⟨(1730,1734),[13, 18]⟩,
  ⟨(1739,1750),[22, 24]⟩,
  ⟨(1740,1743),[15]⟩,
  ⟨(1749,1758),[4, 5]⟩,
  ⟨(1758,1774),[16]⟩,
  ⟨(1771,1780),[21]⟩,
  ⟨(2263,2264),[12]⟩,
  ⟨(2270,2276),[9]⟩,
  ⟨(2280,2284),[23]⟩,
  ⟨(2308,2324),[27]⟩,
  ⟨(2320,2326),[20]⟩,
  ⟨(2361,2372),[19]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1299
