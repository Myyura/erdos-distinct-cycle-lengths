module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R500
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 249), (248, 249), (248, 249), (307, 308), (303, 304), (319, 320), (323, 325), (320, 324), (306, 304), (310, 309), (319, 320), (319, 320), (319, 320), (319, 320), (283, 283)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1430),[0]⟩,
  ⟨(1424,1426),[3]⟩,
  ⟨(1432,1435),[29]⟩,
  ⟨(1440,1442),[7]⟩,
  ⟨(1441,1447),[1]⟩,
  ⟨(1442,1450),[15]⟩,
  ⟨(1531,1535),[18]⟩,
  ⟨(1547,1551),[6]⟩,
  ⟨(1554,1557),[44]⟩,
  ⟨(1558,1561),[40]⟩,
  ⟨(1574,1577),[50]⟩,
  ⟨(1599,1605),[13]⟩,
  ⟨(1721,1729),[2]⟩,
  ⟨(1728,1734),[16]⟩,
  ⟨(1738,1739),[36]⟩,
  ⟨(1756,1762),[11]⟩,
  ⟨(1763,1767),[5]⟩,
  ⟨(1764,1771),[43]⟩,
  ⟨(1869,1872),[56]⟩,
  ⟨(1870,1876),[8]⟩,
  ⟨(1874,1880),[19]⟩,
  ⟨(1881,1886),[31]⟩,
  ⟨(2349,2353),[22]⟩,
  ⟨(2349,2354),[46]⟩,
  ⟨(2350,2358),[4]⟩,
  ⟨(2356,2359),[51]⟩,
  ⟨(2358,2367),[30]⟩,
  ⟨(2360,2363),[33]⟩,
  ⟨(2375,2385),[14]⟩,
  ⟨(2385,2391),[9]⟩,
  ⟨(2386,2394),[23]⟩,
  ⟨(2386,2395),[53]⟩,
  ⟨(2387,2399),[17]⟩,
  ⟨(2393,2400),[41]⟩,
  ⟨(2467,2472),[39]⟩,
  ⟨(2492,2500),[27]⟩,
  ⟨(2535,2542),[48]⟩,
  ⟨(2655,2658),[52]⟩,
  ⟨(2656,2662),[20]⟩,
  ⟨(2657,2666),[32]⟩,
  ⟨(2664,2671),[37]⟩,
  ⟨(2665,2673),[10]⟩,
  ⟨(2671,2674),[49]⟩,
  ⟨(2672,2678),[24]⟩,
  ⟨(2672,2679),[54]⟩,
  ⟨(2673,2682),[42]⟩,
  ⟨(2681,2689),[28]⟩,
  ⟨(2682,2694),[12]⟩,
  ⟨(2683,2688),[38]⟩,
  ⟨(2692,2699),[47]⟩,
  ⟨(2699,2704),[35]⟩,
  ⟨(2702,2714),[26]⟩,
  ⟨(2709,2719),[21]⟩,
  ⟨(2709,2720),[45]⟩,
  ⟨(2725,2736),[55]⟩,
  ⟨(2790,2797),[34]⟩,
  ⟨(2835,2845),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R500
