module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R430
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 319), (286, 285), (322, 321), (302, 302), (302, 303), (320, 322), (302, 304), (367, 367), (262, 263), (298, 299), (327, 328), (333, 333)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1199,1201),[8]⟩,
  ⟨(1226,1227),[3]⟩,
  ⟨(1229,1233),[26]⟩,
  ⟨(1233,1235),[1]⟩,
  ⟨(1506,1509),[7]⟩,
  ⟨(1570,1571),[2]⟩,
  ⟨(1577,1580),[0]⟩,
  ⟨(1580,1586),[6]⟩,
  ⟨(1593,1595),[14]⟩,
  ⟨(1607,1608),[18]⟩,
  ⟨(1609,1613),[25]⟩,
  ⟨(1618,1622),[16]⟩,
  ⟨(1828,1830),[10]⟩,
  ⟨(1859,1862),[22]⟩,
  ⟨(1887,1892),[5]⟩,
  ⟨(1904,1908),[19]⟩,
  ⟨(2088,2094),[11]⟩,
  ⟨(2103,2106),[9]⟩,
  ⟨(2113,2121),[12]⟩,
  ⟨(2159,2165),[4]⟩,
  ⟨(2188,2192),[23]⟩,
  ⟨(2195,2196),[28]⟩,
  ⟨(2202,2205),[27]⟩,
  ⟨(2204,2205),[20]⟩,
  ⟨(2482,2487),[13]⟩,
  ⟨(2520,2527),[24]⟩,
  ⟨(2533,2537),[21]⟩,
  ⟨(2534,2537),[15]⟩,
  ⟨(2591,2596),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R430
