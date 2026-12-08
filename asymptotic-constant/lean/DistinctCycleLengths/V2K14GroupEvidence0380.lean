module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R380
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(346, 348), (302, 304), (328, 327), (304, 305), (278, 280), (296, 294), (309, 308), (288, 286), (296, 296), (294, 296), (270, 270), (333, 335)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1187),[26]⟩,
  ⟨(1196,1202),[1]⟩,
  ⟨(1211,1216),[8]⟩,
  ⟨(1220,1221),[3]⟩,
  ⟨(1435,1436),[16]⟩,
  ⟨(1481,1483),[25]⟩,
  ⟨(1502,1503),[6]⟩,
  ⟨(1536,1537),[14]⟩,
  ⟨(1542,1544),[2]⟩,
  ⟨(1560,1562),[18]⟩,
  ⟨(1583,1584),[7]⟩,
  ⟨(1594,1598),[0]⟩,
  ⟨(1806,1810),[19]⟩,
  ⟨(1812,1815),[5]⟩,
  ⟨(1815,1819),[22]⟩,
  ⟨(1851,1858),[10]⟩,
  ⟨(2047,2049),[12]⟩,
  ⟨(2064,2068),[20]⟩,
  ⟨(2087,2090),[9]⟩,
  ⟨(2111,2114),[28]⟩,
  ⟨(2139,2143),[23]⟩,
  ⟨(2147,2151),[11]⟩,
  ⟨(2158,2165),[4]⟩,
  ⟨(2163,2168),[27]⟩,
  ⟨(2409,2411),[24]⟩,
  ⟨(2438,2439),[15]⟩,
  ⟨(2446,2452),[21]⟩,
  ⟨(2467,2471),[13]⟩,
  ⟨(2473,2474),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R380
