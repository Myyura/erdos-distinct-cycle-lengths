module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1378
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 267), (269, 242), (305, 325), (269, 313), (269, 266), (301, 342), (293, 289), (269, 254), (262, 254), (293, 289), (269, 290), (300, 295), (312, 306), (269, 266), (325, 285)]
def word : Nat → Nat := fun i => (masks0_126[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1132),[0]⟩,
  ⟨(1122,1136),[1]⟩,
  ⟨(1123,1180),[35]⟩,
  ⟨(1125,1175),[14]⟩,
  ⟨(1156,1211),[2]⟩,
  ⟨(1405,1412),[44]⟩,
  ⟨(1409,1412),[6]⟩,
  ⟨(1662,1671),[34]⟩,
  ⟨(1675,1719),[15]⟩,
  ⟨(1682,1683),[4]⟩,
  ⟨(1703,1750),[3]⟩,
  ⟨(1781,1790),[47]⟩,
  ⟨(1903,1932),[18]⟩,
  ⟨(1928,1988),[39]⟩,
  ⟨(1932,1944),[38]⟩,
  ⟨(1933,1961),[26]⟩,
  ⟨(1944,1963),[20]⟩,
  ⟨(1944,2004),[40]⟩,
  ⟨(1945,1989),[27]⟩,
  ⟨(1950,1990),[24]⟩,
  ⟨(1950,2006),[25]⟩,
  ⟨(1988,2000),[41]⟩,
  ⟨(1995,2010),[42]⟩,
  ⟨(1998,2003),[7]⟩,
  ⟨(1999,2000),[32]⟩,
  ⟨(2006,2015),[45]⟩,
  ⟨(2007,2050),[8]⟩,
  ⟨(2011,2012),[30]⟩,
  ⟨(2013,2077),[12]⟩,
  ⟨(2025,2089),[10]⟩,
  ⟨(2037,2069),[13]⟩,
  ⟨(2049,2081),[11]⟩,
  ⟨(2175,2276),[5]⟩,
  ⟨(2221,2280),[16]⟩,
  ⟨(2256,2280),[36]⟩,
  ⟨(2263,2338),[46]⟩,
  ⟨(2331,2334),[49]⟩,
  ⟨(2489,2526),[19]⟩,
  ⟨(2531,2599),[28]⟩,
  ⟨(2538,2549),[21]⟩,
  ⟨(2540,2604),[23]⟩,
  ⟨(2548,2580),[22]⟩,
  ⟨(2583,2587),[29]⟩,
  ⟨(2593,2610),[33]⟩,
  ⟨(2601,2636),[9]⟩,
  ⟨(2604,2605),[43]⟩,
  ⟨(2605,2622),[31]⟩,
  ⟨(2728,2806),[37]⟩,
  ⟨(2772,2815),[17]⟩,
  ⟨(2813,2882),[48]⟩,
  ⟨(2877,2895),[51]⟩,
  ⟨(2881,2923),[50]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1378
