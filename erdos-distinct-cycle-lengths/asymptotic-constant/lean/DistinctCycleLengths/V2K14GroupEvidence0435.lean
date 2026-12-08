module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R435
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 280), (321, 325), (308, 310), (271, 267), (281, 280), (312, 312), (324, 324), (315, 313), (309, 308), (264, 264), (313, 312), (357, 354)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1197),[1]⟩,
  ⟨(1205,1211),[3]⟩,
  ⟨(1209,1212),[26]⟩,
  ⟨(1209,1218),[8]⟩,
  ⟨(1434,1439),[18]⟩,
  ⟨(1484,1492),[16]⟩,
  ⟨(1489,1493),[7]⟩,
  ⟨(1497,1500),[14]⟩,
  ⟨(1548,1551),[0]⟩,
  ⟨(1566,1570),[6]⟩,
  ⟨(1599,1606),[25]⟩,
  ⟨(1623,1625),[2]⟩,
  ⟨(1758,1759),[5]⟩,
  ⟨(1802,1812),[19]⟩,
  ⟨(1846,1852),[10]⟩,
  ⟨(1889,1892),[22]⟩,
  ⟨(2067,2074),[12]⟩,
  ⟨(2071,2073),[20]⟩,
  ⟨(2080,2082),[11]⟩,
  ⟨(2109,2115),[27]⟩,
  ⟨(2126,2127),[9]⟩,
  ⟨(2139,2140),[4]⟩,
  ⟨(2172,2176),[23]⟩,
  ⟨(2186,2187),[28]⟩,
  ⟨(2407,2415),[13]⟩,
  ⟨(2439,2443),[24]⟩,
  ⟨(2439,2446),[21]⟩,
  ⟨(2472,2481),[17]⟩,
  ⟨(2485,2489),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R435
