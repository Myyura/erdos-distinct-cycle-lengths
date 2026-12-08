module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R916
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 275), (269, 270), (293, 294), (297, 289), (293, 294), (305, 312), (293, 294), (321, 313), (268, 276), (269, 270), (299, 298), (269, 270), (269, 270), (301, 302), (269, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1128),[6]⟩,
  ⟨(1135,1152),[0]⟩,
  ⟨(1159,1161),[12, 28]⟩,
  ⟨(1166,1180),[3]⟩,
  ⟨(1407,1410),[25]⟩,
  ⟨(1414,1416),[26]⟩,
  ⟨(1673,1692),[7]⟩,
  ⟨(1697,1701),[18, 32]⟩,
  ⟨(1739,1753),[15]⟩,
  ⟨(1758,1761),[29]⟩,
  ⟨(1939,1944),[27, 35]⟩,
  ⟨(1964,1967),[47, 50]⟩,
  ⟨(1968,1975),[5, 11]⟩,
  ⟨(1979,1999),[4]⟩,
  ⟨(1993,1998),[17]⟩,
  ⟨(2000,2004),[30, 34]⟩,
  ⟨(2004,2022),[16, 24]⟩,
  ⟨(2013,2024),[2, 9]⟩,
  ⟨(2025,2027),[40, 42, 46, 49]⟩,
  ⟨(2035,2037),[1]⟩,
  ⟨(2036,2049),[21]⟩,
  ⟨(2246,2265),[19]⟩,
  ⟨(2270,2274),[44]⟩,
  ⟨(2279,2291),[22]⟩,
  ⟨(2296,2301),[33, 36]⟩,
  ⟨(2525,2532),[31, 38]⟩,
  ⟨(2550,2555),[41, 43]⟩,
  ⟨(2565,2587),[10]⟩,
  ⟨(2586,2592),[37]⟩,
  ⟨(2621,2625),[8]⟩,
  ⟨(2624,2635),[14]⟩,
  ⟨(2646,2648),[13, 20]⟩,
  ⟨(2808,2814),[51]⟩,
  ⟨(2834,2841),[39]⟩,
  ⟨(2840,2843),[23]⟩,
  ⟨(2869,2874),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R916
