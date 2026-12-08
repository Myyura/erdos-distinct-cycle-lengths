module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1128
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(264, 264), (282, 264), (339, 342), (320, 327), (248, 252), (252, 256), (320, 315), (336, 342), (288, 292), (320, 320), (312, 308), (364, 368)]
def word : Nat → Nat := fun i => (masks0_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1179),[9]⟩,
  ⟨(1182,1193),[3]⟩,
  ⟨(1196,1205),[22]⟩,
  ⟨(1215,1226),[0]⟩,
  ⟨(1403,1426),[1]⟩,
  ⟨(1453,1454),[14]⟩,
  ⟨(1462,1474),[7]⟩,
  ⟨(1567,1568),[6]⟩,
  ⟨(1579,1595),[18]⟩,
  ⟨(1588,1609),[19]⟩,
  ⟨(1597,1617),[2]⟩,
  ⟨(1620,1630),[28]⟩,
  ⟨(1724,1730),[4]⟩,
  ⟨(1788,1800),[16]⟩,
  ⟨(1875,1885),[25]⟩,
  ⟨(1887,1901),[10]⟩,
  ⟨(1978,1982),[23]⟩,
  ⟨(2055,2057),[5]⟩,
  ⟨(2103,2116),[11]⟩,
  ⟨(2107,2120),[27]⟩,
  ⟨(2112,2130),[12]⟩,
  ⟨(2141,2151),[15]⟩,
  ⟨(2160,2161),[8]⟩,
  ⟨(2172,2173),[24]⟩,
  ⟨(2399,2402),[13]⟩,
  ⟨(2417,2422),[26]⟩,
  ⟨(2470,2477),[20]⟩,
  ⟨(2507,2522),[17]⟩,
  ⟨(2508,2518),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1128
