module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1604
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 284), (282, 269), (289, 287), (276, 280), (296, 283), (295, 275), (299, 295), (278, 296), (288, 273), (277, 277), (284, 288), (275, 298), (274, 284), (296, 292), (291, 274)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1129),[28]⟩,
  ⟨(1128,1170),[0]⟩,
  ⟨(1129,1162),[27]⟩,
  ⟨(1134,1136),[42]⟩,
  ⟨(1134,1174),[2]⟩,
  ⟨(1412,1416),[3]⟩,
  ⟨(1424,1440),[7]⟩,
  ⟨(1670,1711),[29]⟩,
  ⟨(1692,1709),[14]⟩,
  ⟨(1695,1722),[41]⟩,
  ⟨(1711,1712),[26]⟩,
  ⟨(1714,1762),[1]⟩,
  ⟨(1950,2003),[18]⟩,
  ⟨(1956,2013),[17]⟩,
  ⟨(1960,1979),[32]⟩,
  ⟨(1960,1990),[43]⟩,
  ⟨(1966,1989),[31]⟩,
  ⟨(1968,2016),[10]⟩,
  ⟨(1974,2026),[9]⟩,
  ⟨(1978,1990),[4]⟩,
  ⟨(1978,2003),[37]⟩,
  ⟨(1978,2032),[8]⟩,
  ⟨(1982,2009),[36]⟩,
  ⟨(1984,2010),[47]⟩,
  ⟨(1990,2019),[19]⟩,
  ⟨(1993,2010),[23]⟩,
  ⟨(1995,2000),[33]⟩,
  ⟨(1995,2028),[21]⟩,
  ⟨(1996,2005),[35]⟩,
  ⟨(1999,2014),[22]⟩,
  ⟨(2004,2010),[6]⟩,
  ⟨(2006,2018),[5]⟩,
  ⟨(2252,2291),[15]⟩,
  ⟨(2256,2303),[30]⟩,
  ⟨(2270,2278),[12]⟩,
  ⟨(2272,2277),[40]⟩,
  ⟨(2292,2299),[25]⟩,
  ⟨(2522,2568),[44]⟩,
  ⟨(2540,2581),[38]⟩,
  ⟨(2544,2611),[20]⟩,
  ⟨(2548,2588),[46]⟩,
  ⟨(2554,2560),[50]⟩,
  ⟨(2554,2587),[34]⟩,
  ⟨(2560,2570),[49]⟩,
  ⟨(2562,2584),[45]⟩,
  ⟨(2564,2576),[48]⟩,
  ⟨(2571,2572),[24]⟩,
  ⟨(2828,2852),[11]⟩,
  ⟨(2834,2840),[51]⟩,
  ⟨(2838,2852),[13]⟩,
  ⟨(2838,2883),[16]⟩,
  ⟨(2852,2865),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1604
