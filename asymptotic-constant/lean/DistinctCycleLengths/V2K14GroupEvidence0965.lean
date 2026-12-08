module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R965
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 272), (295, 296), (263, 264), (295, 296), (288, 288), (295, 296), (287, 288), (295, 296), (295, 296), (295, 296), (295, 296), (295, 296), (295, 296), (253, 248), (295, 296)]
def word : Nat → Nat := fun i => (masks0_148[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1131),[1]⟩,
  ⟨(1143,1152),[2]⟩,
  ⟨(1148,1152),[0]⟩,
  ⟨(1172,1176),[15]⟩,
  ⟨(1180,1184),[48]⟩,
  ⟨(1405,1416),[26]⟩,
  ⟨(1432,1433),[12]⟩,
  ⟨(1698,1704),[4]⟩,
  ⟨(1701,1712),[3]⟩,
  ⟨(1720,1721),[49]⟩,
  ⟨(1730,1736),[14]⟩,
  ⟨(1762,1768),[35]⟩,
  ⟨(1946,1952),[20, 28]⟩,
  ⟨(1954,1960),[9]⟩,
  ⟨(1983,1984),[24, 32]⟩,
  ⟨(1986,1992),[8]⟩,
  ⟨(1991,1992),[13]⟩,
  ⟨(1995,2008),[18]⟩,
  ⟨(2003,2016),[7, 41]⟩,
  ⟨(2015,2016),[25, 33]⟩,
  ⟨(2018,2024),[30]⟩,
  ⟨(2023,2024),[46]⟩,
  ⟨(2027,2040),[27]⟩,
  ⟨(2035,2048),[6, 40]⟩,
  ⟨(2050,2056),[31]⟩,
  ⟨(2058,2064),[10, 44]⟩,
  ⟨(2256,2264),[5]⟩,
  ⟨(2283,2296),[16]⟩,
  ⟨(2288,2296),[50]⟩,
  ⟨(2303,2304),[37]⟩,
  ⟨(2320,2328),[34]⟩,
  ⟨(2544,2552),[43]⟩,
  ⟨(2568,2576),[21, 29]⟩,
  ⟨(2576,2584),[42]⟩,
  ⟨(2581,2584),[47]⟩,
  ⟨(2608,2616),[22]⟩,
  ⟨(2616,2624),[11, 45]⟩,
  ⟨(2617,2632),[19]⟩,
  ⟨(2640,2648),[23]⟩,
  ⟨(2838,2848),[17]⟩,
  ⟨(2846,2856),[51]⟩,
  ⟨(2861,2864),[36]⟩,
  ⟨(2870,2880),[39]⟩,
  ⟨(2873,2888),[38]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R965
