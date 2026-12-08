module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1534
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 296), (270, 269), (268, 266), (269, 266), (269, 267), (265, 264), (267, 264), (265, 265), (266, 263), (295, 293), (296, 294), (268, 266), (268, 267), (300, 298), (299, 296)]
def word : Nat → Nat := fun i => (masks0_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1123),[43]⟩,
  ⟨(1121,1128),[29]⟩,
  ⟨(1121,1130),[2]⟩,
  ⟨(1125,1132),[28]⟩,
  ⟨(1128,1134),[0]⟩,
  ⟨(1620,1634),[32]⟩,
  ⟨(1622,1633),[18]⟩,
  ⟨(1623,1631),[36]⟩,
  ⟨(1623,1634),[3, 22]⟩,
  ⟨(1624,1635),[8]⟩,
  ⟨(1625,1637),[9]⟩,
  ⟨(1625,1638),[4]⟩,
  ⟨(1626,1633),[7]⟩,
  ⟨(1628,1638),[5]⟩,
  ⟨(1650,1662),[27]⟩,
  ⟨(1651,1661),[15]⟩,
  ⟨(1653,1663),[42]⟩,
  ⟨(1657,1666),[1]⟩,
  ⟨(1657,1670),[30]⟩,
  ⟨(2178,2193),[41]⟩,
  ⟨(2186,2198),[26]⟩,
  ⟨(2186,2202),[31]⟩,
  ⟨(2187,2203),[16]⟩,
  ⟨(2188,2201),[13]⟩,
  ⟨(2210,2228),[49]⟩,
  ⟨(2211,2223),[44]⟩,
  ⟨(2211,2230),[50]⟩,
  ⟨(2212,2226),[48]⟩,
  ⟨(2213,2225),[37]⟩,
  ⟨(2213,2227),[45]⟩,
  ⟨(2213,2228),[23]⟩,
  ⟨(2214,2227),[38]⟩,
  ⟨(2214,2230),[24, 33]⟩,
  ⟨(2215,2232),[35]⟩,
  ⟨(2216,2227),[46]⟩,
  ⟨(2216,2229),[19]⟩,
  ⟨(2216,2231),[39]⟩,
  ⟨(2216,2234),[25]⟩,
  ⟨(2217,2230),[34]⟩,
  ⟨(2217,2231),[21]⟩,
  ⟨(2218,2232),[6]⟩,
  ⟨(2219,2229),[20]⟩,
  ⟨(2219,2233),[10]⟩,
  ⟨(2657,2675),[11]⟩,
  ⟨(2713,2731),[12]⟩,
  ⟨(2714,2729),[40]⟩,
  ⟨(2715,2734),[52]⟩,
  ⟨(2716,2735),[17]⟩,
  ⟨(2724,2743),[14]⟩,
  ⟨(2805,2826),[51]⟩,
  ⟨(2806,2821),[47]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1534
