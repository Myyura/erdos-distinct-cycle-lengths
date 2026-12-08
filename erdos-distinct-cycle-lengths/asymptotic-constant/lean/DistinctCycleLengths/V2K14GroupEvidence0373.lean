module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R373
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 299), (287, 289), (315, 315), (287, 283), (299, 303), (289, 292), (324, 325), (297, 300), (265, 264), (307, 303), (311, 313), (360, 359)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1193),[26]⟩,
  ⟨(1196,1204),[1]⟩,
  ⟨(1198,1199),[3]⟩,
  ⟨(1209,1211),[8]⟩,
  ⟨(1459,1463),[14]⟩,
  ⟨(1483,1491),[16]⟩,
  ⟨(1486,1490),[7]⟩,
  ⟨(1500,1505),[18]⟩,
  ⟨(1522,1528),[25]⟩,
  ⟨(1591,1592),[6]⟩,
  ⟨(1597,1601),[0, 2]⟩,
  ⟨(1777,1785),[22]⟩,
  ⟨(1807,1809),[10]⟩,
  ⟨(1820,1825),[5]⟩,
  ⟨(1873,1874),[19]⟩,
  ⟨(2055,2058),[11]⟩,
  ⟨(2082,2083),[12]⟩,
  ⟨(2088,2092),[9]⟩,
  ⟨(2096,2106),[23]⟩,
  ⟨(2103,2106),[20]⟩,
  ⟨(2142,2143),[27, 28]⟩,
  ⟨(2165,2170),[4]⟩,
  ⟨(2399,2411),[24]⟩,
  ⟨(2428,2433),[13]⟩,
  ⟨(2458,2466),[15]⟩,
  ⟨(2471,2472),[21]⟩,
  ⟨(2482,2486),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R373
