module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1501
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 289), (289, 277), (324, 336), (290, 299), (304, 298), (293, 296), (329, 358), (260, 265), (288, 297), (290, 280), (316, 301), (346, 358)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1165,1223),[1]⟩,
  ⟨(1167,1200),[26]⟩,
  ⟨(1189,1196),[3]⟩,
  ⟨(1228,1252),[8]⟩,
  ⟨(1426,1446),[14]⟩,
  ⟨(1459,1463),[16]⟩,
  ⟨(1469,1478),[18]⟩,
  ⟨(1503,1517),[25]⟩,
  ⟨(1545,1579),[7]⟩,
  ⟨(1574,1593),[6]⟩,
  ⟨(1604,1630),[2]⟩,
  ⟨(1617,1639),[0]⟩,
  ⟨(1783,1829),[22]⟩,
  ⟨(1800,1841),[5]⟩,
  ⟨(1819,1858),[19]⟩,
  ⟨(1821,1843),[10]⟩,
  ⟨(2056,2073),[20]⟩,
  ⟨(2080,2094),[23]⟩,
  ⟨(2093,2096),[11]⟩,
  ⟨(2110,2129),[12]⟩,
  ⟨(2113,2114),[28]⟩,
  ⟨(2123,2126),[27]⟩,
  ⟨(2140,2166),[9]⟩,
  ⟨(2156,2165),[4]⟩,
  ⟨(2427,2434),[21]⟩,
  ⟨(2428,2440),[24]⟩,
  ⟨(2435,2487),[15]⟩,
  ⟨(2456,2461),[13]⟩,
  ⟨(2472,2502),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1501
