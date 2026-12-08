module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1178
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 313), (285, 296), (372, 339), (332, 358), (237, 261), (335, 321), (238, 263), (330, 343), (341, 350), (241, 259), (315, 323), (277, 262)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1150,1215),[26]⟩,
  ⟨(1152,1193),[1]⟩,
  ⟨(1187,1231),[8]⟩,
  ⟨(1215,1233),[3]⟩,
  ⟨(1406,1428),[6]⟩,
  ⟨(1438,1439),[0]⟩,
  ⟨(1483,1487),[2]⟩,
  ⟨(1549,1606),[16]⟩,
  ⟨(1590,1612),[18]⟩,
  ⟨(1597,1631),[14]⟩,
  ⟨(1598,1599),[25]⟩,
  ⟨(1598,1623),[7]⟩,
  ⟨(1655,1746),[19]⟩,
  ⟨(1815,1816),[5]⟩,
  ⟨(1865,1902),[10]⟩,
  ⟨(1901,1912),[22]⟩,
  ⟨(1928,1975),[4]⟩,
  ⟨(2039,2135),[12]⟩,
  ⟨(2087,2160),[11]⟩,
  ⟨(2112,2179),[20]⟩,
  ⟨(2113,2127),[27]⟩,
  ⟨(2120,2146),[23]⟩,
  ⟨(2120,2190),[9]⟩,
  ⟨(2161,2172),[28]⟩,
  ⟨(2333,2417),[21]⟩,
  ⟨(2406,2443),[15]⟩,
  ⟨(2483,2513),[24]⟩,
  ⟨(2514,2522),[17]⟩,
  ⟨(2525,2528),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1178
