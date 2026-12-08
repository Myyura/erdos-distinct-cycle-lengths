module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1207
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 282), (296, 298), (270, 272), (264, 266), (301, 315), (324, 326), (312, 314), (304, 306), (312, 314), (304, 306), (328, 330), (332, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1202),[3]⟩,
  ⟨(1209,1217),[8]⟩,
  ⟨(1217,1225),[1]⟩,
  ⟨(1232,1240),[26]⟩,
  ⟨(1432,1434),[18]⟩,
  ⟨(1448,1450),[7]⟩,
  ⟨(1478,1480),[14]⟩,
  ⟨(1505,1507),[0]⟩,
  ⟨(1521,1543),[16]⟩,
  ⟨(1536,1538),[2]⟩,
  ⟨(1598,1600),[6, 25]⟩,
  ⟨(1812,1824),[10]⟩,
  ⟨(1817,1829),[19]⟩,
  ⟨(1818,1830),[22]⟩,
  ⟨(1819,1831),[5]⟩,
  ⟨(2067,2093),[20]⟩,
  ⟨(2083,2109),[9]⟩,
  ⟨(2104,2106),[11]⟩,
  ⟨(2115,2117),[27]⟩,
  ⟨(2145,2171),[12]⟩,
  ⟨(2146,2148),[28]⟩,
  ⟨(2161,2163),[4, 23]⟩,
  ⟨(2403,2419),[15]⟩,
  ⟨(2418,2426),[13, 17]⟩,
  ⟨(2424,2432),[21]⟩,
  ⟨(2443,2459),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1207
