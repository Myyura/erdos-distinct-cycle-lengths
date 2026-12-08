module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1301
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 269), (352, 340), (312, 302), (233, 247), (291, 317), (272, 308), (316, 305), (268, 288), (355, 347), (248, 243), (307, 311), (288, 280)]
def word : Nat → Nat := fun i => (masks0_100[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1158,1159),[26]⟩,
  ⟨(1163,1212),[16]⟩,
  ⟨(1167,1168),[0, 1]⟩,
  ⟨(1184,1193),[3]⟩,
  ⟨(1195,1216),[7]⟩,
  ⟨(1639,1706),[6]⟩,
  ⟨(1644,1680),[18]⟩,
  ⟨(1648,1680),[5]⟩,
  ⟨(1653,1654),[17]⟩,
  ⟨(1717,1757),[14]⟩,
  ⟨(1726,1818),[23]⟩,
  ⟨(1727,1757),[4]⟩,
  ⟨(1750,1766),[25]⟩,
  ⟨(1750,1780),[8]⟩,
  ⟨(1783,1797),[2]⟩,
  ⟨(1786,1794),[13]⟩,
  ⟨(1789,1803),[19]⟩,
  ⟨(1814,1869),[21]⟩,
  ⟨(1847,1865),[22]⟩,
  ⟨(1885,1930),[10]⟩,
  ⟨(1889,1897),[9]⟩,
  ⟨(2311,2352),[24]⟩,
  ⟨(2332,2387),[15]⟩,
  ⟨(2339,2340),[11]⟩,
  ⟨(2346,2353),[20]⟩,
  ⟨(2366,2395),[27]⟩,
  ⟨(2377,2402),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1301
