module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R856
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 295), (270, 270), (310, 307), (290, 289), (302, 303), (303, 306), (350, 352), (262, 262), (295, 297), (286, 287), (326, 329), (346, 346)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1170),[3]⟩,
  ⟨(1192,1197),[1]⟩,
  ⟨(1193,1198),[26]⟩,
  ⟨(1233,1235),[8]⟩,
  ⟨(1419,1422),[14]⟩,
  ⟨(1440,1442),[18]⟩,
  ⟨(1483,1489),[16]⟩,
  ⟨(1532,1540),[25]⟩,
  ⟨(1539,1540),[7]⟩,
  ⟨(1602,1603),[0]⟩,
  ⟨(1602,1604),[2]⟩,
  ⟨(1611,1620),[6]⟩,
  ⟨(1790,1794),[22]⟩,
  ⟨(1821,1826),[10]⟩,
  ⟨(1821,1827),[5]⟩,
  ⟨(1836,1839),[19]⟩,
  ⟨(2046,2047),[20]⟩,
  ⟨(2072,2079),[23]⟩,
  ⟨(2088,2096),[11]⟩,
  ⟨(2095,2097),[27]⟩,
  ⟨(2095,2098),[28]⟩,
  ⟨(2143,2147),[9]⟩,
  ⟨(2151,2159),[4]⟩,
  ⟨(2152,2163),[12]⟩,
  ⟨(2424,2430),[21]⟩,
  ⟨(2433,2435),[15]⟩,
  ⟨(2442,2451),[24]⟩,
  ⟨(2450,2456),[13]⟩,
  ⟨(2481,2486),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R856
