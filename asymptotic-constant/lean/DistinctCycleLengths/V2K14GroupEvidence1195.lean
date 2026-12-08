module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1195
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 290), (278, 280), (278, 280), (278, 280), (278, 280), (326, 328), (278, 280), (316, 326), (278, 280), (293, 290), (293, 290), (278, 280), (288, 282), (293, 290), (293, 290)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1142),[0, 2, 28]⟩,
  ⟨(1142,1152),[27]⟩,
  ⟨(1228,1234),[42]⟩,
  ⟨(1428,1446),[7]⟩,
  ⟨(1448,1450),[3]⟩,
  ⟨(1698,1700),[1, 29]⟩,
  ⟨(1702,1708),[26]⟩,
  ⟨(1784,1794),[14]⟩,
  ⟨(1794,1796),[41]⟩,
  ⟨(2014,2026),[8, 9, 10, 35, 36, 37]⟩,
  ⟨(2024,2028),[17, 18, 19, 21, 22, 23, 43, 47]⟩,
  ⟨(2030,2034),[4, 5, 6, 31, 32, 33]⟩,
  ⟨(2254,2260),[30]⟩,
  ⟨(2262,2264),[25]⟩,
  ⟨(2340,2354),[15]⟩,
  ⟨(2350,2356),[12, 40]⟩,
  ⟨(2600,2606),[38]⟩,
  ⟨(2608,2610),[20, 24, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2610,2620),[34]⟩,
  ⟨(2820,2822),[51]⟩,
  ⟨(2896,2914),[16]⟩,
  ⟨(2906,2916),[11, 13, 39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1195
