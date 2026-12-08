module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R913
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 276), (269, 270), (293, 294), (311, 287), (293, 294), (293, 314), (293, 294), (335, 311), (254, 278), (269, 270), (301, 298), (269, 270), (269, 270), (301, 302), (269, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1109,1156),[0]⟩,
  ⟨(1124,1128),[6]⟩,
  ⟨(1159,1161),[28]⟩,
  ⟨(1160,1162),[12]⟩,
  ⟨(1162,1208),[3]⟩,
  ⟨(1409,1410),[25]⟩,
  ⟨(1415,1417),[26]⟩,
  ⟨(1647,1696),[7]⟩,
  ⟨(1697,1701),[32]⟩,
  ⟨(1698,1702),[18]⟩,
  ⟨(1736,1782),[15]⟩,
  ⟨(1760,1761),[29]⟩,
  ⟨(1938,1945),[27, 35]⟩,
  ⟨(1952,2004),[4]⟩,
  ⟨(1966,1967),[47, 50]⟩,
  ⟨(1967,1976),[5, 11]⟩,
  ⟨(1980,2026),[16, 24]⟩,
  ⟨(1995,1998),[17]⟩,
  ⟨(2001,2005),[30, 34]⟩,
  ⟨(2010,2051),[2, 9]⟩,
  ⟨(2027,2029),[40, 42, 46, 49]⟩,
  ⟨(2032,2079),[21]⟩,
  ⟨(2036,2038),[1]⟩,
  ⟨(2221,2270),[19]⟩,
  ⟨(2271,2275),[44]⟩,
  ⟨(2276,2320),[22]⟩,
  ⟨(2298,2301),[33, 36]⟩,
  ⟨(2524,2533),[31, 38]⟩,
  ⟨(2538,2592),[10]⟩,
  ⟨(2552,2555),[41, 43]⟩,
  ⟨(2587,2593),[37]⟩,
  ⟨(2620,2665),[14]⟩,
  ⟨(2622,2626),[8]⟩,
  ⟨(2648,2650),[13, 20]⟩,
  ⟨(2809,2815),[51]⟩,
  ⟨(2836,2841),[39]⟩,
  ⟨(2843,2844),[23]⟩,
  ⟨(2872,2875),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R913
