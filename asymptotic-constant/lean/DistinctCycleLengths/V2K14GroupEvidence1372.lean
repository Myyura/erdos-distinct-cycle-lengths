module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1372
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 282), (318, 321), (330, 333), (318, 322), (328, 335), (366, 369), (313, 309), (277, 271), (318, 321), (289, 282), (318, 327), (275, 271)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1195),[6]⟩,
  ⟨(1196,1202),[15]⟩,
  ⟨(1221,1222),[0]⟩,
  ⟨(1243,1250),[26]⟩,
  ⟨(1552,1558),[8]⟩,
  ⟨(1555,1556),[22]⟩,
  ⟨(1567,1568),[7]⟩,
  ⟨(1571,1587),[13]⟩,
  ⟨(1607,1621),[2]⟩,
  ⟨(1607,1624),[17]⟩,
  ⟨(1614,1616),[3]⟩,
  ⟨(1619,1634),[1]⟩,
  ⟨(1846,1853),[16]⟩,
  ⟨(1867,1868),[5, 25]⟩,
  ⟨(1897,1898),[11]⟩,
  ⟨(2110,2118),[23]⟩,
  ⟨(2125,2126),[28]⟩,
  ⟨(2137,2138),[14]⟩,
  ⟨(2137,2139),[27]⟩,
  ⟨(2159,2166),[20]⟩,
  ⟨(2168,2182),[19]⟩,
  ⟨(2169,2178),[4]⟩,
  ⟨(2173,2175),[18]⟩,
  ⟨(2491,2500),[21]⟩,
  ⟨(2515,2522),[10]⟩,
  ⟨(2539,2547),[24]⟩,
  ⟨(2542,2554),[12]⟩,
  ⟨(2609,2637),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1372
