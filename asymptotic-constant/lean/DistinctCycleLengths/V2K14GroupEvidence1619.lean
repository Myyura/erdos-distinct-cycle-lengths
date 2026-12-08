module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1619
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 309), (309, 308), (312, 311), (311, 309), (190, 194), (192, 193), (192, 193), (308, 306), (315, 312), (311, 310), (312, 309), (307, 305), (314, 317), (315, 312), (309, 306)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1235,1245),[9]⟩,
  ⟨(1236,1242),[28]⟩,
  ⟨(1238,1244),[41]⟩,
  ⟨(1238,1246),[15]⟩,
  ⟨(1240,1245),[14]⟩,
  ⟨(1241,1246),[4]⟩,
  ⟨(1615,1617),[7]⟩,
  ⟨(1617,1619),[35]⟩,
  ⟨(1623,1629),[2, 16]⟩,
  ⟨(1623,1631),[44]⟩,
  ⟨(1625,1629),[0]⟩,
  ⟨(1626,1627),[11]⟩,
  ⟨(1627,1628),[19, 51]⟩,
  ⟨(1627,1630),[3]⟩,
  ⟨(1628,1632),[1]⟩,
  ⟨(1630,1634),[30]⟩,
  ⟨(2234,2244),[8, 24]⟩,
  ⟨(2234,2246),[49]⟩,
  ⟨(2235,2241),[22]⟩,
  ⟨(2236,2244),[10]⟩,
  ⟨(2237,2243),[48]⟩,
  ⟨(2239,2251),[18]⟩,
  ⟨(2241,2249),[42]⟩,
  ⟨(2243,2248),[25]⟩,
  ⟨(2243,2249),[29]⟩,
  ⟨(2243,2253),[31]⟩,
  ⟨(2244,2247),[12]⟩,
  ⟨(2245,2248),[6]⟩,
  ⟨(2246,2247),[45]⟩,
  ⟨(2246,2249),[39]⟩,
  ⟨(2247,2248),[32]⟩,
  ⟨(2247,2250),[34, 38]⟩,
  ⟨(2248,2256),[17]⟩,
  ⟨(2250,2258),[43]⟩,
  ⟨(2251,2256),[27]⟩,
  ⟨(2252,2257),[5]⟩,
  ⟨(2252,2259),[46]⟩,
  ⟨(2253,2256),[13]⟩,
  ⟨(2850,2866),[23]⟩,
  ⟨(2852,2864),[50]⟩,
  ⟨(2854,2864),[37]⟩,
  ⟨(2854,2868),[36]⟩,
  ⟨(2864,2871),[26]⟩,
  ⟨(2865,2872),[21]⟩,
  ⟨(2866,2873),[52]⟩,
  ⟨(2867,2874),[47]⟩,
  ⟨(2868,2879),[20]⟩,
  ⟨(2869,2876),[53]⟩,
  ⟨(2871,2876),[40]⟩,
  ⟨(2872,2881),[33]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1619
