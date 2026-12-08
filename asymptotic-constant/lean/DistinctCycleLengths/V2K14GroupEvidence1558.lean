module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1558
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 299), (271, 270), (270, 271), (266, 268), (272, 273), (266, 273), (272, 269), (263, 261), (262, 274), (300, 295), (311, 295), (259, 270), (271, 276), (299, 297), (299, 289)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1140),[43]⟩,
  ⟨(1129,1132),[2]⟩,
  ⟨(1132,1140),[29]⟩,
  ⟨(1132,1144),[0]⟩,
  ⟨(1138,1140),[28]⟩,
  ⟨(1625,1653),[36]⟩,
  ⟨(1627,1647),[8]⟩,
  ⟨(1633,1641),[22]⟩,
  ⟨(1633,1649),[5]⟩,
  ⟨(1633,1659),[7]⟩,
  ⟨(1636,1643),[4]⟩,
  ⟨(1637,1650),[9]⟩,
  ⟨(1642,1647),[32]⟩,
  ⟨(1644,1645),[3]⟩,
  ⟨(1654,1661),[18]⟩,
  ⟨(1658,1672),[42]⟩,
  ⟨(1666,1678),[30]⟩,
  ⟨(1666,1680),[15]⟩,
  ⟨(1673,1674),[27]⟩,
  ⟨(1678,1683),[1]⟩,
  ⟨(2192,2207),[41]⟩,
  ⟨(2198,2214),[13]⟩,
  ⟨(2200,2218),[16]⟩,
  ⟨(2212,2217),[31]⟩,
  ⟨(2220,2227),[26]⟩,
  ⟨(2222,2241),[25]⟩,
  ⟨(2225,2235),[49]⟩,
  ⟨(2225,2239),[37]⟩,
  ⟨(2227,2233),[23]⟩,
  ⟨(2228,2245),[50]⟩,
  ⟨(2230,2243),[24]⟩,
  ⟨(2232,2251),[33]⟩,
  ⟨(2233,2234),[39]⟩,
  ⟨(2233,2235),[6, 35]⟩,
  ⟨(2235,2242),[38]⟩,
  ⟨(2237,2241),[48]⟩,
  ⟨(2238,2257),[45]⟩,
  ⟨(2240,2241),[10]⟩,
  ⟨(2241,2245),[34]⟩,
  ⟨(2244,2265),[19]⟩,
  ⟨(2245,2249),[21]⟩,
  ⟨(2246,2259),[44]⟩,
  ⟨(2247,2251),[46]⟩,
  ⟨(2255,2257),[20]⟩,
  ⟨(2672,2705),[11]⟩,
  ⟨(2732,2749),[12]⟩,
  ⟨(2736,2748),[14]⟩,
  ⟨(2738,2761),[40]⟩,
  ⟨(2751,2752),[17]⟩,
  ⟨(2754,2761),[52]⟩,
  ⟨(2818,2849),[51]⟩,
  ⟨(2837,2847),[47]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1558
