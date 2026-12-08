module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1177
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 271), (324, 328), (290, 298), (268, 269), (178, 199), (268, 269), (290, 298), (313, 307), (353, 326), (317, 299), (276, 271), (288, 283)]
def word : Nat → Nat := fun i => (masks0_107[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(896,946),[13]⟩,
  ⟨(906,913),[14]⟩,
  ⟨(1121,1122),[0, 2]⟩,
  ⟨(1377,1393),[3]⟩,
  ⟨(1399,1402),[21]⟩,
  ⟨(1475,1516),[12]⟩,
  ⟨(1483,1485),[15]⟩,
  ⟨(1626,1632),[18]⟩,
  ⟨(1642,1643),[17, 19]⟩,
  ⟨(1668,1676),[1]⟩,
  ⟨(1689,1691),[7, 9]⟩,
  ⟨(1723,1732),[8]⟩,
  ⟨(1918,1919),[4]⟩,
  ⟨(1924,1944),[24]⟩,
  ⟨(1929,1935),[5]⟩,
  ⟨(1941,1954),[23]⟩,
  ⟨(1963,1976),[6]⟩,
  ⟨(1982,1988),[22]⟩,
  ⟨(2029,2040),[16]⟩,
  ⟨(2030,2062),[11]⟩,
  ⟨(2216,2231),[10]⟩,
  ⟨(2226,2228),[20]⟩,
  ⟨(2394,2423),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1177
