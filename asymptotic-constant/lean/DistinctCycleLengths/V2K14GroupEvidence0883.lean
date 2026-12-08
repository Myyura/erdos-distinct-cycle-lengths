module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R883
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 271), (299, 299), (291, 291), (326, 325), (287, 286), (353, 352), (331, 332), (329, 328), (275, 274), (274, 273), (314, 313), (327, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1169,1171),[1]⟩,
  ⟨(1207,1209),[26]⟩,
  ⟨(1213,1215),[8]⟩,
  ⟨(1215,1217),[3]⟩,
  ⟨(1488,1491),[18]⟩,
  ⟨(1493,1494),[7]⟩,
  ⟨(1507,1508),[0]⟩,
  ⟨(1562,1563),[2]⟩,
  ⟨(1575,1578),[14]⟩,
  ⟨(1595,1598),[25]⟩,
  ⟨(1598,1599),[6]⟩,
  ⟨(1604,1609),[16]⟩,
  ⟨(1786,1790),[5]⟩,
  ⟨(1810,1812),[10]⟩,
  ⟨(1872,1874),[19]⟩,
  ⟨(1876,1878),[22]⟩,
  ⟨(2051,2054),[27]⟩,
  ⟨(2106,2109),[28]⟩,
  ⟨(2115,2120),[20]⟩,
  ⟨(2120,2123),[9]⟩,
  ⟨(2126,2129),[11]⟩,
  ⟨(2138,2141),[23]⟩,
  ⟨(2141,2142),[4]⟩,
  ⟨(2155,2160),[12]⟩,
  ⟨(2427,2431),[13]⟩,
  ⟨(2447,2451),[24]⟩,
  ⟨(2469,2471),[21]⟩,
  ⟨(2540,2542),[17]⟩,
  ⟨(2541,2543),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R883
