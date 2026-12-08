module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1336
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(244, 245), (292, 293), (292, 293), (292, 293), (308, 300), (292, 293), (292, 293), (292, 293), (292, 287), (292, 291), (292, 293), (286, 285), (286, 285), (250, 249), (292, 293)]
def word : Nat → Nat := fun i => (masks0_125[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1122,1126),[1]⟩,
  ⟨(1131,1136),[12]⟩,
  ⟨(1162,1164),[6]⟩,
  ⟨(1164,1168),[27]⟩,
  ⟨(1171,1178),[3]⟩,
  ⟨(1405,1406),[25]⟩,
  ⟨(1412,1415),[26]⟩,
  ⟨(1698,1702),[15]⟩,
  ⟨(1700,1704),[8]⟩,
  ⟨(1709,1714),[18]⟩,
  ⟨(1710,1712),[29]⟩,
  ⟨(1749,1762),[31]⟩,
  ⟨(1943,1948),[35]⟩,
  ⟨(1948,1951),[9]⟩,
  ⟨(1950,1958),[11]⟩,
  ⟨(1951,1954),[28]⟩,
  ⟨(1954,1959),[2]⟩,
  ⟨(1958,1964),[5]⟩,
  ⟨(1983,1990),[51]⟩,
  ⟨(1990,1993),[34]⟩,
  ⟨(1996,1997),[0]⟩,
  ⟨(1996,1999),[17]⟩,
  ⟨(1996,2006),[4]⟩,
  ⟨(1998,2012),[47]⟩,
  ⟨(2000,2006),[30]⟩,
  ⟨(2006,2012),[21]⟩,
  ⟨(2029,2032),[23]⟩,
  ⟨(2032,2033),[49]⟩,
  ⟨(2037,2038),[16]⟩,
  ⟨(2038,2041),[42]⟩,
  ⟨(2048,2054),[46]⟩,
  ⟨(2056,2060),[40]⟩,
  ⟨(2245,2256),[20]⟩,
  ⟨(2276,2280),[22]⟩,
  ⟨(2280,2282),[43]⟩,
  ⟨(2288,2290),[36]⟩,
  ⟨(2297,2304),[33]⟩,
  ⟨(2528,2542),[38]⟩,
  ⟨(2536,2548),[32]⟩,
  ⟨(2574,2575),[7]⟩,
  ⟨(2574,2584),[10]⟩,
  ⟨(2577,2580),[44]⟩,
  ⟨(2578,2584),[37]⟩,
  ⟨(2592,2602),[41]⟩,
  ⟨(2600,2602),[14]⟩,
  ⟨(2630,2638),[19]⟩,
  ⟨(2638,2644),[13]⟩,
  ⟨(2816,2818),[24]⟩,
  ⟨(2824,2828),[45]⟩,
  ⟨(2835,2840),[48]⟩,
  ⟨(2858,2860),[50]⟩,
  ⟨(2875,2882),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1336
