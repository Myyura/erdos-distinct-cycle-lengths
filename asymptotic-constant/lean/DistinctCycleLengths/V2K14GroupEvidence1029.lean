module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1029
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 287), (365, 368), (319, 320), (317, 320), (317, 320), (318, 320), (313, 316), (270, 275), (317, 320), (294, 287), (317, 320), (294, 287)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1199,1202),[26]⟩,
  ⟨(1210,1218),[6]⟩,
  ⟨(1214,1226),[0]⟩,
  ⟨(1248,1250),[15]⟩,
  ⟨(1539,1555),[17]⟩,
  ⟨(1558,1563),[8]⟩,
  ⟨(1562,1563),[7]⟩,
  ⟨(1562,1567),[13]⟩,
  ⟨(1584,1599),[22]⟩,
  ⟨(1609,1611),[3]⟩,
  ⟨(1613,1615),[1, 2]⟩,
  ⟨(1829,1838),[25]⟩,
  ⟨(1850,1856),[5]⟩,
  ⟨(1882,1890),[16]⟩,
  ⟨(1902,1907),[11]⟩,
  ⟨(2123,2125),[20]⟩,
  ⟨(2125,2127),[19]⟩,
  ⟨(2129,2131),[18]⟩,
  ⟨(2141,2154),[14]⟩,
  ⟨(2172,2173),[23]⟩,
  ⟨(2176,2177),[27, 28]⟩,
  ⟨(2185,2197),[4]⟩,
  ⟨(2467,2478),[24]⟩,
  ⟨(2512,2526),[21]⟩,
  ⟨(2537,2538),[10]⟩,
  ⟨(2541,2542),[12]⟩,
  ⟨(2583,2604),[9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1029
