module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1325
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(279, 274), (282, 278), (282, 254), (294, 290), (296, 292), (258, 290), (294, 290), (282, 278), (282, 278), (313, 308), (279, 274), (294, 266), (294, 302), (274, 298), (279, 298)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1136),[0]⟩,
  ⟨(1129,1164),[2]⟩,
  ⟨(1132,1150),[42]⟩,
  ⟨(1140,1141),[27]⟩,
  ⟨(1150,1168),[28]⟩,
  ⟨(1404,1448),[7]⟩,
  ⟨(1410,1414),[3]⟩,
  ⟨(1674,1684),[14]⟩,
  ⟨(1686,1707),[1]⟩,
  ⟨(1708,1722),[26]⟩,
  ⟨(1715,1742),[41]⟩,
  ⟨(1720,1746),[29]⟩,
  ⟨(1938,1956),[22]⟩,
  ⟨(1938,1992),[8]⟩,
  ⟨(1950,1963),[23]⟩,
  ⟨(1950,1999),[9]⟩,
  ⟨(1951,1998),[6]⟩,
  ⟨(1952,1970),[21]⟩,
  ⟨(1960,2014),[36]⟩,
  ⟨(1962,2004),[17]⟩,
  ⟨(1965,2012),[5]⟩,
  ⟨(1972,2021),[37]⟩,
  ⟨(1974,2028),[35]⟩,
  ⟨(1982,2024),[4]⟩,
  ⟨(1984,2026),[43]⟩,
  ⟨(1998,2016),[47]⟩,
  ⟨(2001,2012),[19]⟩,
  ⟨(2008,2014),[31]⟩,
  ⟨(2011,2058),[33]⟩,
  ⟨(2012,2013),[10]⟩,
  ⟨(2018,2024),[18]⟩,
  ⟨(2028,2070),[32]⟩,
  ⟨(2230,2300),[25]⟩,
  ⟨(2252,2254),[15]⟩,
  ⟨(2257,2276),[12]⟩,
  ⟨(2288,2317),[30]⟩,
  ⟨(2296,2310),[40]⟩,
  ⟨(2532,2560),[48]⟩,
  ⟨(2535,2560),[24]⟩,
  ⟨(2544,2567),[49]⟩,
  ⟨(2545,2546),[20]⟩,
  ⟨(2555,2592),[34]⟩,
  ⟨(2567,2568),[46]⟩,
  ⟨(2581,2582),[45]⟩,
  ⟨(2581,2606),[50]⟩,
  ⟨(2582,2593),[38]⟩,
  ⟨(2594,2598),[44]⟩,
  ⟨(2822,2823),[16]⟩,
  ⟨(2832,2874),[39]⟩,
  ⟨(2832,2910),[51]⟩,
  ⟨(2835,2846),[13]⟩,
  ⟨(2838,2844),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1325
