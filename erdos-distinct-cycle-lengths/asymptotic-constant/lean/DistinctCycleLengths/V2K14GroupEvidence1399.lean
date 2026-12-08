module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1399
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 272), (269, 270), (293, 294), (293, 294), (269, 270), (293, 294), (308, 309), (309, 308), (269, 270), (269, 270), (293, 294), (300, 300), (312, 310), (269, 270), (301, 302)]
def word : Nat → Nat := fun i => (masks0_123[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1128),[1]⟩,
  ⟨(1140,1142),[28]⟩,
  ⟨(1163,1166),[49]⟩,
  ⟨(1168,1170),[3]⟩,
  ⟨(1171,1175),[0]⟩,
  ⟨(1409,1415),[14]⟩,
  ⟨(1458,1459),[12]⟩,
  ⟨(1706,1710),[4]⟩,
  ⟨(1709,1715),[2]⟩,
  ⟨(1722,1724),[29]⟩,
  ⟨(1732,1737),[48]⟩,
  ⟨(1765,1768),[23]⟩,
  ⟨(1939,1946),[32, 34]⟩,
  ⟨(1964,1972),[15, 17]⟩,
  ⟨(1981,1984),[38]⟩,
  ⟨(1986,1993),[33]⟩,
  ⟨(1995,2003),[16]⟩,
  ⟨(2003,2008),[6, 8]⟩,
  ⟨(2006,2010),[21]⟩,
  ⟨(2011,2017),[40]⟩,
  ⟨(2022,2024),[47]⟩,
  ⟨(2037,2041),[18, 20]⟩,
  ⟨(2045,2046),[10]⟩,
  ⟨(2050,2055),[7]⟩,
  ⟨(2053,2055),[44, 46]⟩,
  ⟨(2092,2093),[11, 13]⟩,
  ⟨(2260,2264),[30]⟩,
  ⟨(2270,2277),[50]⟩,
  ⟨(2291,2297),[5]⟩,
  ⟨(2334,2339),[22]⟩,
  ⟨(2347,2350),[26]⟩,
  ⟨(2566,2574),[41, 43]⟩,
  ⟨(2567,2572),[36]⟩,
  ⟨(2572,2581),[35]⟩,
  ⟨(2592,2598),[19]⟩,
  ⟨(2597,2605),[42]⟩,
  ⟨(2608,2612),[45]⟩,
  ⟨(2614,2619),[37, 39]⟩,
  ⟨(2636,2643),[9]⟩,
  ⟨(2845,2851),[31]⟩,
  ⟨(2852,2859),[51]⟩,
  ⟨(2872,2879),[24]⟩,
  ⟨(2885,2890),[27]⟩,
  ⟨(2916,2921),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1399
