module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1319
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(326, 326), (316, 316), (314, 313), (324, 323), (274, 273), (312, 311), (286, 286), (300, 300), (378, 377), (288, 287), (284, 284), (258, 258)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1199,1200),[1]⟩,
  ⟨(1227,1230),[3]⟩,
  ⟨(1231,1234),[8]⟩,
  ⟨(1250,1252),[26]⟩,
  ⟨(1426,1428),[6]⟩,
  ⟨(1456,1458),[0]⟩,
  ⟨(1457,1458),[2]⟩,
  ⟨(1491,1494),[16]⟩,
  ⟨(1530,1532),[25]⟩,
  ⟨(1549,1552),[18]⟩,
  ⟨(1576,1578),[14]⟩,
  ⟨(1625,1628),[7]⟩,
  ⟨(1727,1730),[19]⟩,
  ⟨(1794,1798),[5]⟩,
  ⟨(1884,1886),[10]⟩,
  ⟨(1903,1906),[22]⟩,
  ⟨(2057,2060),[4]⟩,
  ⟨(2096,2100),[20]⟩,
  ⟨(2134,2138),[27]⟩,
  ⟨(2135,2138),[28]⟩,
  ⟨(2141,2146),[12]⟩,
  ⟨(2161,2164),[23]⟩,
  ⟨(2172,2176),[9]⟩,
  ⟨(2226,2230),[11]⟩,
  ⟨(2380,2382),[21]⟩,
  ⟨(2380,2384),[15]⟩,
  ⟨(2401,2404),[17]⟩,
  ⟨(2470,2474),[24]⟩,
  ⟨(2479,2484),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1319
