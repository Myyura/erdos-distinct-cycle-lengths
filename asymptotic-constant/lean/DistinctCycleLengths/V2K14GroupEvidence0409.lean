module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R409
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 272), (299, 299), (291, 291), (326, 325), (287, 286), (354, 351), (330, 334), (330, 326), (275, 274), (275, 271), (315, 313), (326, 330)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1170,1172),[1]⟩,
  ⟨(1205,1210),[26]⟩,
  ⟨(1212,1219),[3]⟩,
  ⟨(1214,1215),[8]⟩,
  ⟨(1485,1493),[18]⟩,
  ⟨(1493,1496),[7]⟩,
  ⟨(1505,1513),[0]⟩,
  ⟨(1561,1567),[2]⟩,
  ⟨(1573,1580),[14]⟩,
  ⟨(1594,1600),[25]⟩,
  ⟨(1599,1600),[6]⟩,
  ⟨(1601,1612),[16]⟩,
  ⟨(1784,1793),[5]⟩,
  ⟨(1812,1813),[10]⟩,
  ⟨(1872,1874),[19]⟩,
  ⟨(1875,1879),[22]⟩,
  ⟨(2050,2055),[27]⟩,
  ⟨(2104,2111),[28]⟩,
  ⟨(2111,2123),[20]⟩,
  ⟨(2122,2123),[9]⟩,
  ⟨(2126,2130),[11]⟩,
  ⟨(2138,2142),[23]⟩,
  ⟨(2142,2143),[4]⟩,
  ⟨(2154,2162),[12]⟩,
  ⟨(2427,2433),[13]⟩,
  ⟨(2447,2453),[24]⟩,
  ⟨(2470,2472),[21]⟩,
  ⟨(2542,2543),[15, 17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R409
