module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1603
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 279), (320, 323), (320, 321), (320, 319), (317, 316), (320, 321), (322, 323), (288, 285), (313, 314), (290, 286), (320, 319), (287, 285)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1201,1207),[0]⟩,
  ⟨(1206,1211),[15, 26]⟩,
  ⟨(1213,1219),[6]⟩,
  ⟨(1554,1560),[13]⟩,
  ⟨(1556,1558),[7]⟩,
  ⟨(1557,1559),[8]⟩,
  ⟨(1558,1560),[1]⟩,
  ⟨(1560,1565),[17]⟩,
  ⟨(1563,1566),[22]⟩,
  ⟨(1567,1569),[2]⟩,
  ⟨(1572,1574),[3]⟩,
  ⟨(1842,1846),[11]⟩,
  ⟨(1844,1852),[5]⟩,
  ⟨(1847,1850),[25]⟩,
  ⟨(1849,1852),[16]⟩,
  ⟨(2122,2131),[27]⟩,
  ⟨(2123,2133),[14]⟩,
  ⟨(2125,2130),[23]⟩,
  ⟨(2129,2138),[18]⟩,
  ⟨(2133,2138),[28]⟩,
  ⟨(2133,2139),[4]⟩,
  ⟨(2134,2143),[19]⟩,
  ⟨(2135,2144),[20]⟩,
  ⟨(2478,2483),[24]⟩,
  ⟨(2483,2485),[10]⟩,
  ⟨(2485,2487),[12]⟩,
  ⟨(2492,2497),[21]⟩,
  ⟨(2552,2556),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1603
