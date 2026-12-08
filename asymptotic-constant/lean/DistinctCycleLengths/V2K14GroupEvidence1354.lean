module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1354
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 265), (318, 314), (270, 278), (348, 330), (294, 290), (307, 302), (269, 265), (276, 271), (269, 277), (270, 278), (294, 290), (294, 290), (269, 265), (306, 302), (269, 265)]
def word : Nat → Nat := fun i => (masks0_151[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1122,1126),[21]⟩,
  ⟨(1134,1150),[3]⟩,
  ⟨(1141,1146),[42]⟩,
  ⟨(1156,1187),[0]⟩,
  ⟨(1184,1189),[7]⟩,
  ⟨(1411,1420),[6]⟩,
  ⟨(1416,1426),[26]⟩,
  ⟨(1683,1684),[35]⟩,
  ⟨(1690,1703),[10]⟩,
  ⟨(1710,1749),[4]⟩,
  ⟨(1726,1727),[14]⟩,
  ⟨(1755,1781),[43]⟩,
  ⟨(1912,1917),[27]⟩,
  ⟨(1936,1941),[31]⟩,
  ⟨(1936,1954),[38]⟩,
  ⟨(1948,1954),[45]⟩,
  ⟨(1955,1971),[16]⟩,
  ⟨(1967,1971),[9]⟩,
  ⟨(1979,1995),[20]⟩,
  ⟨(1979,2008),[25]⟩,
  ⟨(1991,1995),[13]⟩,
  ⟨(2001,2032),[15]⟩,
  ⟨(2008,2014),[47]⟩,
  ⟨(2013,2032),[8]⟩,
  ⟨(2015,2032),[2]⟩,
  ⟨(2020,2038),[30]⟩,
  ⟨(2020,2051),[37]⟩,
  ⟨(2032,2051),[44]⟩,
  ⟨(2037,2069),[5]⟩,
  ⟨(2044,2075),[33]⟩,
  ⟨(2056,2075),[40]⟩,
  ⟨(2061,2093),[1]⟩,
  ⟨(2232,2241),[17]⟩,
  ⟨(2266,2302),[11]⟩,
  ⟨(2285,2287),[28]⟩,
  ⟨(2297,2319),[36]⟩,
  ⟨(2309,2343),[46]⟩,
  ⟨(2504,2505),[48]⟩,
  ⟨(2528,2529),[50]⟩,
  ⟨(2540,2566),[34]⟩,
  ⟨(2552,2566),[41]⟩,
  ⟨(2583,2620),[23]⟩,
  ⟨(2605,2644),[19]⟩,
  ⟨(2605,2657),[24]⟩,
  ⟨(2612,2626),[49]⟩,
  ⟨(2617,2644),[12]⟩,
  ⟨(2629,2681),[22]⟩,
  ⟨(2793,2799),[32]⟩,
  ⟨(2808,2840),[18]⟩,
  ⟨(2851,2881),[39]⟩,
  ⟨(2865,2896),[51]⟩,
  ⟨(2901,2920),[29]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1354
