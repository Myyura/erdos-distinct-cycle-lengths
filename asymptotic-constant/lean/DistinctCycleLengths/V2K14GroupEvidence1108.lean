module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1108
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 314), (272, 265), (292, 288), (244, 286), (284, 280), (284, 270), (284, 304), (260, 256), (339, 316), (284, 280), (284, 256), (284, 304), (349, 299), (284, 280), (284, 280)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1136),[48]⟩,
  ⟨(1122,1191),[16]⟩,
  ⟨(1134,1139),[1]⟩,
  ⟨(1163,1177),[11]⟩,
  ⟨(1179,1187),[3]⟩,
  ⟨(1407,1416),[0]⟩,
  ⟨(1411,1418),[26]⟩,
  ⟨(1658,1752),[7]⟩,
  ⟨(1675,1745),[45]⟩,
  ⟨(1698,1725),[5]⟩,
  ⟨(1701,1757),[14]⟩,
  ⟨(1730,1759),[36]⟩,
  ⟨(1908,1924),[42]⟩,
  ⟨(1914,2025),[44]⟩,
  ⟨(1922,1927),[40]⟩,
  ⟨(1922,1975),[8]⟩,
  ⟨(1924,1956),[10]⟩,
  ⟨(1962,2025),[12]⟩,
  ⟨(1967,1984),[47]⟩,
  ⟨(1977,1997),[27]⟩,
  ⟨(1978,1979),[22]⟩,
  ⟨(1984,2080),[31]⟩,
  ⟨(1989,2039),[17]⟩,
  ⟨(1999,2013),[6]⟩,
  ⟨(2006,2016),[2]⟩,
  ⟨(2011,2018),[4]⟩,
  ⟨(2021,2068),[19]⟩,
  ⟨(2033,2102),[29]⟩,
  ⟨(2037,2039),[35]⟩,
  ⟨(2038,2061),[15]⟩,
  ⟨(2061,2086),[33]⟩,
  ⟨(2068,2069),[37]⟩,
  ⟨(2204,2263),[9]⟩,
  ⟨(2226,2264),[41]⟩,
  ⟨(2260,2348),[18]⟩,
  ⟨(2285,2368),[32]⟩,
  ⟨(2309,2325),[34]⟩,
  ⟨(2523,2615),[46]⟩,
  ⟨(2544,2648),[25]⟩,
  ⟨(2545,2557),[23]⟩,
  ⟨(2559,2581),[51]⟩,
  ⟨(2571,2615),[13]⟩,
  ⟨(2574,2576),[49]⟩,
  ⟨(2578,2579),[50]⟩,
  ⟨(2593,2670),[24]⟩,
  ⟨(2600,2634),[20]⟩,
  ⟨(2634,2648),[39]⟩,
  ⟨(2772,2775),[43]⟩,
  ⟨(2825,2827),[21]⟩,
  ⟨(2849,2874),[28]⟩,
  ⟨(2864,2934),[30]⟩,
  ⟨(2868,2916),[38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1108
