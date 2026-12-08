module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1348
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 276), (293, 294), (269, 270), (311, 287), (293, 294), (285, 286), (293, 294), (335, 311), (254, 278), (293, 314), (285, 286), (269, 270), (301, 298), (269, 270), (269, 270)]
def word : Nat → Nat := fun i => (masks0_154[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1109,1156),[29]⟩,
  ⟨(1116,1120),[0]⟩,
  ⟨(1160,1162),[2]⟩,
  ⟨(1162,1208),[1]⟩,
  ⟨(1181,1182),[48]⟩,
  ⟨(1394,1418),[20]⟩,
  ⟨(1397,1415),[6]⟩,
  ⟨(1687,1736),[28]⟩,
  ⟨(1690,1694),[3]⟩,
  ⟨(1705,1709),[23]⟩,
  ⟨(1720,1721),[49]⟩,
  ⟨(1736,1782),[4]⟩,
  ⟨(1912,1944),[17]⟩,
  ⟨(1938,1965),[33]⟩,
  ⟨(1940,1966),[21]⟩,
  ⟨(1952,1984),[16]⟩,
  ⟨(1975,2004),[42]⟩,
  ⟨(1977,1993),[7]⟩,
  ⟨(1978,1996),[15]⟩,
  ⟨(1978,2005),[32]⟩,
  ⟨(1985,2001),[8]⟩,
  ⟨(1995,2018),[47]⟩,
  ⟨(1999,2021),[11, 13]⟩,
  ⟨(2003,2026),[46]⟩,
  ⟨(2006,2027),[36, 38]⟩,
  ⟨(2007,2029),[10, 12]⟩,
  ⟨(2018,2036),[14]⟩,
  ⟨(2038,2059),[40]⟩,
  ⟨(2040,2064),[18]⟩,
  ⟨(2243,2249),[25]⟩,
  ⟨(2261,2310),[30]⟩,
  ⟨(2268,2312),[5]⟩,
  ⟨(2283,2289),[22]⟩,
  ⟨(2294,2295),[50]⟩,
  ⟨(2524,2553),[35]⟩,
  ⟨(2552,2575),[37, 39]⟩,
  ⟨(2553,2584),[43]⟩,
  ⟨(2564,2593),[34]⟩,
  ⟨(2565,2579),[9]⟩,
  ⟨(2588,2610),[19]⟩,
  ⟨(2618,2637),[41]⟩,
  ⟨(2640,2665),[45]⟩,
  ⟨(2648,2673),[44]⟩,
  ⟨(2817,2823),[27]⟩,
  ⟨(2821,2829),[24]⟩,
  ⟨(2824,2827),[51]⟩,
  ⟨(2857,2863),[26]⟩,
  ⟨(2883,2884),[31]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1348
