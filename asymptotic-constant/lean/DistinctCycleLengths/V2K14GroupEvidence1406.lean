module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1406
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 290), (278, 280), (278, 280), (278, 280), (278, 280), (326, 327), (278, 280), (317, 324), (278, 280), (293, 290), (293, 294), (278, 280), (288, 282), (293, 290), (293, 290)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1142),[0, 2, 28]⟩,
  ⟨(1146,1152),[27]⟩,
  ⟨(1229,1235),[42]⟩,
  ⟨(1429,1444),[7]⟩,
  ⟨(1448,1449),[3]⟩,
  ⟨(1698,1700),[1, 29]⟩,
  ⟨(1706,1708),[26]⟩,
  ⟨(1785,1795),[14]⟩,
  ⟨(1793,1795),[41]⟩,
  ⟨(2015,2024),[8, 9, 10, 35, 36, 37]⟩,
  ⟨(2024,2031),[21, 22, 23, 47]⟩,
  ⟨(2025,2030),[17, 18, 19, 43]⟩,
  ⟨(2029,2034),[4, 5, 6, 31, 32, 33]⟩,
  ⟨(2254,2260),[30]⟩,
  ⟨(2264,2266),[25]⟩,
  ⟨(2341,2355),[15]⟩,
  ⟨(2351,2353),[12, 40]⟩,
  ⟨(2601,2604),[38]⟩,
  ⟨(2609,2620),[34]⟩,
  ⟨(2610,2611),[20, 24, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2820,2826),[51]⟩,
  ⟨(2897,2915),[16]⟩,
  ⟨(2907,2913),[11, 13, 39]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1406
