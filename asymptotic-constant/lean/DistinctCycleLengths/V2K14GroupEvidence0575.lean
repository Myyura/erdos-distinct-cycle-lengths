module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R575
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 313), (315, 317), (377, 378), (276, 274), (310, 312), (254, 253), (323, 322), (273, 271), (288, 286), (290, 292), (299, 298), (305, 303)]
def word : Nat → Nat := fun i => (masks0_55[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1175,1176),[14]⟩,
  ⟨(1175,1179),[8]⟩,
  ⟨(1215,1217),[6]⟩,
  ⟨(1236,1240),[3]⟩,
  ⟨(1408,1412),[16]⟩,
  ⟨(1411,1419),[24]⟩,
  ⟨(1424,1428),[25]⟩,
  ⟨(1490,1493),[1]⟩,
  ⟨(1573,1576),[7]⟩,
  ⟨(1574,1576),[21]⟩,
  ⟨(1588,1593),[5]⟩,
  ⟨(1627,1628),[0]⟩,
  ⟨(1781,1782),[18]⟩,
  ⟨(1784,1786),[12]⟩,
  ⟨(1802,1803),[22]⟩,
  ⟨(1871,1873),[2]⟩,
  ⟨(2027,2031),[19]⟩,
  ⟨(2044,2049),[10]⟩,
  ⟨(2057,2058),[11]⟩,
  ⟨(2109,2112),[4]⟩,
  ⟨(2140,2142),[20]⟩,
  ⟨(2144,2147),[13]⟩,
  ⟨(2145,2147),[28]⟩,
  ⟨(2177,2179),[15]⟩,
  ⟨(2408,2409),[26]⟩,
  ⟨(2410,2411),[27]⟩,
  ⟨(2412,2419),[17]⟩,
  ⟨(2433,2436),[23]⟩,
  ⟨(2440,2442),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R575
