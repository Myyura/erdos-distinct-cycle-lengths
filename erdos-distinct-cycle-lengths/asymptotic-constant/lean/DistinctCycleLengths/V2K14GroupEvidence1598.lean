module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1598
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(340, 343), (258, 262), (334, 331), (326, 333), (264, 279), (334, 324), (333, 331), (329, 342), (282, 271), (276, 270), (327, 316), (333, 337)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1187,1202),[3]⟩,
  ⟨(1189,1200),[1]⟩,
  ⟨(1205,1220),[8]⟩,
  ⟨(1214,1220),[26]⟩,
  ⟨(1577,1585),[2]⟩,
  ⟨(1578,1603),[6]⟩,
  ⟨(1580,1594),[16]⟩,
  ⟨(1587,1604),[14]⟩,
  ⟨(1590,1605),[25]⟩,
  ⟨(1604,1621),[0]⟩,
  ⟨(1605,1619),[18]⟩,
  ⟨(1609,1615),[7]⟩,
  ⟨(1861,1870),[22]⟩,
  ⟨(1861,1892),[19]⟩,
  ⟨(1862,1866),[10]⟩,
  ⟨(1863,1875),[5]⟩,
  ⟨(2114,2133),[20]⟩,
  ⟨(2123,2124),[9]⟩,
  ⟨(2124,2142),[12]⟩,
  ⟨(2129,2139),[28]⟩,
  ⟨(2134,2149),[11]⟩,
  ⟨(2138,2146),[4]⟩,
  ⟨(2140,2158),[23]⟩,
  ⟨(2158,2173),[27]⟩,
  ⟨(2511,2539),[15]⟩,
  ⟨(2522,2534),[21]⟩,
  ⟨(2525,2552),[13]⟩,
  ⟨(2537,2543),[24]⟩,
  ⟨(2656,2657),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1598
