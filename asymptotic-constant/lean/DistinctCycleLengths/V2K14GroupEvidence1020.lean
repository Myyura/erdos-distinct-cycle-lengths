module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1020
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 307), (314, 312), (314, 307), (314, 307), (182, 208), (194, 196), (194, 198), (312, 307), (312, 307), (313, 308), (314, 307), (313, 306), (310, 321), (312, 307), (312, 307)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1227,1249),[9]⟩,
  ⟨(1228,1256),[15]⟩,
  ⟨(1234,1255),[28, 41]⟩,
  ⟨(1241,1247),[14]⟩,
  ⟨(1242,1246),[4]⟩,
  ⟨(1623,1639),[44]⟩,
  ⟨(1626,1648),[3, 19]⟩,
  ⟨(1627,1633),[30]⟩,
  ⟨(1627,1640),[2]⟩,
  ⟨(1628,1632),[35]⟩,
  ⟨(1628,1634),[0, 16]⟩,
  ⟨(1628,1637),[1]⟩,
  ⟨(1629,1636),[7]⟩,
  ⟨(1636,1638),[51]⟩,
  ⟨(1639,1640),[11]⟩,
  ⟨(2236,2264),[49]⟩,
  ⟨(2237,2267),[31]⟩,
  ⟨(2240,2265),[8]⟩,
  ⟨(2241,2268),[18]⟩,
  ⟨(2246,2256),[48]⟩,
  ⟨(2247,2253),[10, 24]⟩,
  ⟨(2247,2255),[43]⟩,
  ⟨(2249,2261),[34]⟩,
  ⟨(2250,2257),[22]⟩,
  ⟨(2250,2260),[39]⟩,
  ⟨(2250,2265),[6]⟩,
  ⟨(2250,2266),[38]⟩,
  ⟨(2251,2256),[17]⟩,
  ⟨(2251,2261),[13, 27, 46]⟩,
  ⟨(2251,2264),[12]⟩,
  ⟨(2253,2268),[32, 45]⟩,
  ⟨(2254,2255),[29, 42]⟩,
  ⟨(2254,2267),[25]⟩,
  ⟨(2255,2262),[5]⟩,
  ⟨(2850,2892),[36]⟩,
  ⟨(2854,2893),[23]⟩,
  ⟨(2865,2889),[33]⟩,
  ⟨(2867,2880),[37, 50]⟩,
  ⟨(2869,2890),[20]⟩,
  ⟨(2874,2878),[52]⟩,
  ⟨(2875,2877),[47]⟩,
  ⟨(2878,2879),[21, 26]⟩,
  ⟨(2878,2881),[40, 53]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 54 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 54 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1020
