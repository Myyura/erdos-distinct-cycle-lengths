module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1172
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(279, 274), (282, 278), (282, 254), (306, 278), (296, 292), (313, 308), (258, 290), (274, 298), (282, 278), (282, 302), (279, 274), (294, 266), (294, 302), (282, 278), (279, 298)]
def word : Nat → Nat := fun i => (masks0_124[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1136),[0]⟩,
  ⟨(1132,1150),[14]⟩,
  ⟨(1140,1141),[23]⟩,
  ⟨(1142,1159),[26]⟩,
  ⟨(1146,1158),[1]⟩,
  ⟨(1419,1422),[3, 36]⟩,
  ⟨(1665,1676),[40]⟩,
  ⟨(1680,1702),[2]⟩,
  ⟨(1690,1751),[24]⟩,
  ⟨(1715,1742),[11]⟩,
  ⟨(1731,1752),[27]⟩,
  ⟨(1938,1956),[22]⟩,
  ⟨(1944,1997),[35]⟩,
  ⟨(1950,1999),[33]⟩,
  ⟨(1951,1998),[6]⟩,
  ⟨(1952,1970),[21]⟩,
  ⟨(1958,1972),[19]⟩,
  ⟨(1960,2014),[10]⟩,
  ⟨(1962,2004),[43]⟩,
  ⟨(1965,2012),[5]⟩,
  ⟨(1972,2030),[46]⟩,
  ⟨(1974,2028),[9]⟩,
  ⟨(1980,2030),[7]⟩,
  ⟨(1982,2076),[32]⟩,
  ⟨(1987,2016),[50]⟩,
  ⟨(1992,1997),[4]⟩,
  ⟨(1992,2035),[15]⟩,
  ⟨(2008,2014),[29]⟩,
  ⟨(2012,2013),[34]⟩,
  ⟨(2018,2024),[44]⟩,
  ⟨(2028,2070),[30]⟩,
  ⟨(2224,2295),[25]⟩,
  ⟨(2237,2286),[41]⟩,
  ⟨(2248,2268),[37]⟩,
  ⟨(2292,2325),[12]⟩,
  ⟨(2297,2314),[28]⟩,
  ⟨(2528,2550),[20]⟩,
  ⟨(2538,2565),[49]⟩,
  ⟨(2544,2567),[47]⟩,
  ⟨(2550,2552),[45]⟩,
  ⟨(2550,2608),[8]⟩,
  ⟨(2560,2598),[31]⟩,
  ⟨(2562,2613),[16]⟩,
  ⟨(2567,2568),[18]⟩,
  ⟨(2581,2582),[17]⟩,
  ⟨(2581,2606),[48]⟩,
  ⟨(2803,2848),[42]⟩,
  ⟨(2818,2858),[39]⟩,
  ⟨(2820,2878),[38]⟩,
  ⟨(2826,2869),[13]⟩,
  ⟨(2858,2890),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1172
