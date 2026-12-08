module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R914
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 275), (269, 270), (293, 294), (307, 291), (293, 294), (296, 311), (293, 294), (331, 315), (258, 274), (269, 270), (300, 298), (269, 270), (269, 270), (301, 302), (269, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1149),[0]⟩,
  ⟨(1124,1128),[6]⟩,
  ⟨(1159,1161),[12, 28]⟩,
  ⟨(1170,1200),[3]⟩,
  ⟨(1408,1410),[25]⟩,
  ⟨(1414,1417),[26]⟩,
  ⟨(1654,1689),[7]⟩,
  ⟨(1697,1701),[18, 32]⟩,
  ⟨(1743,1773),[15]⟩,
  ⟨(1759,1762),[29]⟩,
  ⟨(1938,1944),[27, 35]⟩,
  ⟨(1959,1996),[4]⟩,
  ⟨(1965,1967),[47, 50]⟩,
  ⟨(1967,1975),[5, 11]⟩,
  ⟨(1986,2019),[16, 24]⟩,
  ⟨(1994,1998),[17]⟩,
  ⟨(2000,2005),[30, 34]⟩,
  ⟨(2017,2043),[2, 9]⟩,
  ⟨(2027,2028),[40, 42, 46, 49]⟩,
  ⟨(2035,2038),[1]⟩,
  ⟨(2040,2070),[21]⟩,
  ⟨(2227,2262),[19]⟩,
  ⟨(2270,2274),[44]⟩,
  ⟨(2283,2311),[22]⟩,
  ⟨(2297,2302),[33, 36]⟩,
  ⟨(2524,2532),[31, 38]⟩,
  ⟨(2545,2584),[10]⟩,
  ⟨(2551,2555),[41, 43]⟩,
  ⟨(2586,2593),[37]⟩,
  ⟨(2621,2626),[8]⟩,
  ⟨(2628,2656),[14]⟩,
  ⟨(2648,2649),[13, 20]⟩,
  ⟨(2808,2814),[51]⟩,
  ⟨(2835,2842),[39]⟩,
  ⟨(2841,2844),[23]⟩,
  ⟨(2870,2875),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R914
