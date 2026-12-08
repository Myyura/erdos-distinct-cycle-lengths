module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1001
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 362), (348, 350), (348, 350), (288, 290), (295, 278), (288, 290), (300, 278), (312, 314), (286, 290), (288, 290), (288, 290), (288, 290), (288, 290), (288, 290), (289, 290)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1438,1447),[40]⟩,
  ⟨(1438,1448),[18]⟩,
  ⟨(1438,1452),[13]⟩,
  ⟨(1438,1453),[44]⟩,
  ⟨(1462,1474),[50]⟩,
  ⟨(1463,1474),[6]⟩,
  ⟨(1548,1582),[29]⟩,
  ⟨(1553,1570),[3]⟩,
  ⟨(1558,1567),[1]⟩,
  ⟨(1558,1570),[7]⟩,
  ⟨(1572,1606),[15]⟩,
  ⟨(1582,1597),[0]⟩,
  ⟨(1716,1747),[31]⟩,
  ⟨(1729,1740),[56]⟩,
  ⟨(1752,1757),[19]⟩,
  ⟨(1752,1763),[8]⟩,
  ⟨(1834,1872),[36]⟩,
  ⟨(1843,1860),[11]⟩,
  ⟨(1848,1858),[5]⟩,
  ⟨(1849,1860),[16]⟩,
  ⟨(1868,1884),[2]⟩,
  ⟨(1872,1884),[43]⟩,
  ⟨(2296,2324),[27]⟩,
  ⟨(2332,2334),[39]⟩,
  ⟨(2332,2338),[48]⟩,
  ⟨(2411,2452),[22]⟩,
  ⟨(2420,2440),[46]⟩,
  ⟨(2424,2440),[41]⟩,
  ⟨(2428,2429),[9, 33]⟩,
  ⟨(2428,2435),[51]⟩,
  ⟨(2434,2476),[23]⟩,
  ⟨(2440,2467),[17]⟩,
  ⟨(2443,2464),[53]⟩,
  ⟨(2449,2464),[14, 30]⟩,
  ⟨(2452,2454),[4]⟩,
  ⟨(2610,2633),[25]⟩,
  ⟨(2610,2634),[34]⟩,
  ⟨(2701,2742),[28]⟩,
  ⟨(2706,2729),[38]⟩,
  ⟨(2706,2730),[20, 52]⟩,
  ⟨(2710,2730),[35]⟩,
  ⟨(2711,2730),[24, 49]⟩,
  ⟨(2718,2720),[54]⟩,
  ⟨(2725,2766),[42]⟩,
  ⟨(2729,2754),[47]⟩,
  ⟨(2730,2754),[10]⟩,
  ⟨(2734,2754),[21]⟩,
  ⟨(2735,2754),[37]⟩,
  ⟨(2742,2743),[26, 45]⟩,
  ⟨(2742,2744),[12, 32]⟩,
  ⟨(2742,2748),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1001
