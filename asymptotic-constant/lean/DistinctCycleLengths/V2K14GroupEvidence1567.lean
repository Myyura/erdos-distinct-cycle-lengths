module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1567
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 269), (265, 268), (289, 293), (269, 271), (289, 291), (352, 345), (293, 292), (291, 292), (296, 298), (264, 268), (313, 310), (269, 271), (267, 270), (300, 299), (267, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1124),[3, 6]⟩,
  ⟨(1151,1157),[28]⟩,
  ⟨(1156,1163),[12]⟩,
  ⟨(1205,1208),[0]⟩,
  ⟨(1415,1421),[26]⟩,
  ⟨(1416,1420),[25]⟩,
  ⟨(1685,1697),[32]⟩,
  ⟨(1694,1701),[18]⟩,
  ⟨(1694,1705),[15]⟩,
  ⟨(1738,1745),[7]⟩,
  ⟨(1766,1767),[29]⟩,
  ⟨(1919,1936),[27]⟩,
  ⟨(1919,1940),[35]⟩,
  ⟨(1946,1959),[5]⟩,
  ⟨(1946,1963),[11]⟩,
  ⟨(1950,1961),[2]⟩,
  ⟨(1950,1965),[9]⟩,
  ⟨(1967,1979),[47, 50]⟩,
  ⟨(1993,2003),[30]⟩,
  ⟨(1994,2002),[17]⟩,
  ⟨(1998,2004),[21]⟩,
  ⟨(2001,2009),[34]⟩,
  ⟨(2034,2040),[4]⟩,
  ⟨(2038,2042),[1]⟩,
  ⟨(2041,2046),[40, 42]⟩,
  ⟨(2048,2049),[46, 49]⟩,
  ⟨(2082,2083),[16]⟩,
  ⟨(2085,2090),[24]⟩,
  ⟨(2232,2243),[22]⟩,
  ⟨(2263,2278),[44]⟩,
  ⟨(2297,2306),[36]⟩,
  ⟨(2301,2306),[33]⟩,
  ⟨(2316,2322),[19]⟩,
  ⟨(2497,2518),[31]⟩,
  ⟨(2497,2522),[38]⟩,
  ⟨(2545,2561),[41, 43]⟩,
  ⟨(2576,2586),[14]⟩,
  ⟨(2579,2591),[37]⟩,
  ⟨(2620,2628),[10]⟩,
  ⟨(2624,2630),[8]⟩,
  ⟨(2664,2667),[13]⟩,
  ⟨(2669,2672),[20]⟩,
  ⟨(2801,2816),[51]⟩,
  ⟨(2831,2846),[39]⟩,
  ⟨(2854,2864),[23]⟩,
  ⟨(2875,2883),[48]⟩,
  ⟨(2879,2887),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1567
