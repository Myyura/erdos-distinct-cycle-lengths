module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R449
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(351, 347), (284, 286), (336, 338), (331, 328), (315, 314), (272, 274), (316, 319), (260, 261), (300, 301), (308, 311), (280, 282), (292, 293)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1192),[26]⟩,
  ⟨(1200,1209),[3]⟩,
  ⟨(1229,1230),[1]⟩,
  ⟨(1236,1238),[8]⟩,
  ⟨(1404,1411),[25]⟩,
  ⟨(1458,1459),[16]⟩,
  ⟨(1468,1479),[6]⟩,
  ⟨(1496,1498),[14]⟩,
  ⟨(1508,1518),[2]⟩,
  ⟨(1585,1586),[18]⟩,
  ⟨(1610,1611),[0]⟩,
  ⟨(1633,1634),[7]⟩,
  ⟨(1768,1779),[22]⟩,
  ⟨(1822,1826),[19]⟩,
  ⟨(1837,1838),[10]⟩,
  ⟨(1862,1866),[5]⟩,
  ⟨(2060,2072),[28]⟩,
  ⟨(2074,2076),[23]⟩,
  ⟨(2114,2120),[20]⟩,
  ⟨(2122,2129),[12]⟩,
  ⟨(2138,2144),[4]⟩,
  ⟨(2162,2165),[27]⟩,
  ⟨(2162,2166),[11]⟩,
  ⟨(2162,2168),[9]⟩,
  ⟨(2406,2413),[15]⟩,
  ⟨(2422,2427),[21]⟩,
  ⟨(2430,2436),[24]⟩,
  ⟨(2438,2442),[17]⟩,
  ⟨(2470,2474),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R449
