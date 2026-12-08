module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1615
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 300), (311, 304), (310, 306), (315, 310), (201, 200), (203, 204), (195, 197), (311, 314), (309, 312), (313, 308), (312, 304), (311, 312), (309, 311), (316, 317), (305, 307)]
def word : Nat → Nat := fun i => (masks0_157[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1220,1244),[15]⟩,
  ⟨(1222,1246),[28, 41]⟩,
  ⟨(1234,1244),[4]⟩,
  ⟨(1241,1247),[14]⟩,
  ⟨(1247,1255),[9]⟩,
  ⟨(1627,1636),[0]⟩,
  ⟨(1629,1635),[7]⟩,
  ⟨(1632,1638),[1]⟩,
  ⟨(1633,1642),[3]⟩,
  ⟨(1634,1639),[11]⟩,
  ⟨(1635,1640),[2]⟩,
  ⟨(1636,1643),[51]⟩,
  ⟨(1637,1644),[44]⟩,
  ⟨(1637,1645),[22]⟩,
  ⟨(1640,1648),[17]⟩,
  ⟨(1641,1646),[29]⟩,
  ⟨(1647,1652),[32]⟩,
  ⟨(2239,2261),[48]⟩,
  ⟨(2241,2260),[42]⟩,
  ⟨(2242,2263),[25]⟩,
  ⟨(2242,2264),[43]⟩,
  ⟨(2243,2264),[18]⟩,
  ⟨(2245,2247),[12]⟩,
  ⟨(2247,2266),[16, 45]⟩,
  ⟨(2248,2263),[38]⟩,
  ⟨(2249,2264),[31]⟩,
  ⟨(2251,2267),[35]⟩,
  ⟨(2252,2254),[6]⟩,
  ⟨(2253,2257),[26]⟩,
  ⟨(2253,2272),[19]⟩,
  ⟨(2254,2270),[30]⟩,
  ⟨(2255,2256),[8]⟩,
  ⟨(2258,2259),[49]⟩,
  ⟨(2258,2265),[10]⟩,
  ⟨(2260,2264),[21]⟩,
  ⟨(2260,2267),[13]⟩,
  ⟨(2264,2265),[5]⟩,
  ⟨(2267,2268),[46]⟩,
  ⟨(2272,2275),[37]⟩,
  ⟨(2274,2277),[40]⟩,
  ⟨(2855,2873),[52]⟩,
  ⟨(2862,2880),[47]⟩,
  ⟨(2864,2879),[23]⟩,
  ⟨(2867,2879),[39]⟩,
  ⟨(2870,2879),[36]⟩,
  ⟨(2872,2889),[50]⟩,
  ⟨(2873,2888),[20]⟩,
  ⟨(2874,2886),[34]⟩,
  ⟨(2874,2891),[53]⟩,
  ⟨(2878,2895),[24]⟩,
  ⟨(2879,2888),[33]⟩,
  ⟨(2880,2897),[27]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1615
