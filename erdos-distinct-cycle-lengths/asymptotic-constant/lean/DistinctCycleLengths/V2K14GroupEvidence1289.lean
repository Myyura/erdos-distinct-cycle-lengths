module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1289
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 275), (269, 270), (293, 294), (303, 295), (293, 294), (269, 270), (293, 294), (269, 270), (301, 302), (327, 319), (300, 307), (262, 270), (300, 299), (269, 270), (269, 270)]
def word : Nat → Nat := fun i => (masks0_120[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1128),[1]⟩,
  ⟨(1132,1136),[0]⟩,
  ⟨(1159,1161),[34]⟩,
  ⟨(1160,1162),[3]⟩,
  ⟨(1165,1166),[14]⟩,
  ⟨(1400,1416),[25]⟩,
  ⟨(1429,1442),[26]⟩,
  ⟨(1670,1676),[2]⟩,
  ⟨(1689,1693),[35]⟩,
  ⟨(1698,1702),[4]⟩,
  ⟨(1739,1740),[15]⟩,
  ⟨(1786,1787),[46]⟩,
  ⟨(1939,1944),[7, 9]⟩,
  ⟨(1947,1952),[6]⟩,
  ⟨(1960,1980),[19, 21]⟩,
  ⟨(1965,1968),[13]⟩,
  ⟨(1968,1988),[18]⟩,
  ⟨(1986,2004),[23]⟩,
  ⟨(1994,2012),[22, 24]⟩,
  ⟨(2001,2005),[38]⟩,
  ⟨(2017,2028),[28]⟩,
  ⟨(2025,2036),[27, 29]⟩,
  ⟨(2027,2029),[42, 44]⟩,
  ⟨(2035,2037),[45]⟩,
  ⟨(2041,2054),[30, 32]⟩,
  ⟨(2049,2062),[33]⟩,
  ⟨(2227,2233),[36]⟩,
  ⟨(2244,2250),[5]⟩,
  ⟨(2277,2280),[16]⟩,
  ⟨(2316,2319),[47]⟩,
  ⟨(2360,2361),[49]⟩,
  ⟨(2533,2540),[8]⟩,
  ⟨(2551,2556),[11]⟩,
  ⟨(2554,2576),[20]⟩,
  ⟨(2559,2564),[10, 12]⟩,
  ⟨(2587,2593),[40]⟩,
  ⟨(2595,2601),[39, 41]⟩,
  ⟨(2621,2625),[43]⟩,
  ⟨(2637,2648),[31]⟩,
  ⟨(2801,2807),[37]⟩,
  ⟨(2823,2828),[17]⟩,
  ⟨(2854,2859),[48]⟩,
  ⟨(2890,2893),[50]⟩,
  ⟨(2898,2901),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1289
