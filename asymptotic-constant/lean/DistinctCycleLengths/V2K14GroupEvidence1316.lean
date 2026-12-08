module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1316
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 299), (299, 299), (291, 291), (326, 325), (275, 274), (354, 351), (323, 324), (287, 286), (301, 299), (275, 271), (322, 323), (326, 330)]
def word : Nat → Nat := fun i => (masks0_73[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1186),[26]⟩,
  ⟨(1195,1196),[1]⟩,
  ⟨(1212,1219),[3]⟩,
  ⟨(1214,1215),[16]⟩,
  ⟨(1485,1493),[11]⟩,
  ⟨(1515,1518),[0]⟩,
  ⟨(1525,1527),[15]⟩,
  ⟨(1561,1567),[2]⟩,
  ⟨(1572,1578),[9]⟩,
  ⟨(1573,1580),[7]⟩,
  ⟨(1589,1590),[25]⟩,
  ⟨(1599,1600),[6]⟩,
  ⟨(1809,1817),[5]⟩,
  ⟨(1823,1826),[12]⟩,
  ⟨(1850,1855),[22]⟩,
  ⟨(1860,1862),[18]⟩,
  ⟨(2050,2055),[27]⟩,
  ⟨(2082,2089),[13]⟩,
  ⟨(2099,2101),[28]⟩,
  ⟨(2122,2123),[17]⟩,
  ⟨(2138,2142),[23]⟩,
  ⟨(2148,2152),[4]⟩,
  ⟨(2154,2162),[20]⟩,
  ⟨(2155,2164),[19]⟩,
  ⟨(2447,2453),[24]⟩,
  ⟨(2470,2472),[14]⟩,
  ⟨(2476,2481),[21]⟩,
  ⟨(2493,2495),[8]⟩,
  ⟨(2542,2543),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1316
