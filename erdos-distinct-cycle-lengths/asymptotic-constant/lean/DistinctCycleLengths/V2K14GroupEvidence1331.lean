module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1331
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (310, 308), (278, 277), (306, 307), (310, 308), (270, 269), (294, 297), (290, 291), (326, 329), (326, 328), (326, 328), (350, 353)]
def word : Nat → Nat := fun i => (masks0_49[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1204,1210),[16]⟩,
  ⟨(1208,1210),[3]⟩,
  ⟨(1208,1212),[7]⟩,
  ⟨(1232,1234),[17]⟩,
  ⟨(1475,1478),[15]⟩,
  ⟨(1510,1511),[1, 9]⟩,
  ⟨(1542,1551),[13]⟩,
  ⟨(1562,1565),[0, 4]⟩,
  ⟨(1618,1625),[12]⟩,
  ⟨(1618,1629),[28]⟩,
  ⟨(1824,1826),[20]⟩,
  ⟨(1828,1832),[23]⟩,
  ⟨(1856,1862),[2]⟩,
  ⟨(1860,1868),[11]⟩,
  ⟨(2066,2069),[19]⟩,
  ⟨(2089,2090),[22]⟩,
  ⟨(2098,2105),[5]⟩,
  ⟨(2122,2129),[25]⟩,
  ⟨(2174,2179),[8]⟩,
  ⟨(2174,2183),[18, 21, 24]⟩,
  ⟨(2452,2460),[10]⟩,
  ⟨(2476,2478),[6]⟩,
  ⟨(2476,2484),[26]⟩,
  ⟨(2480,2488),[27]⟩,
  ⟨(2516,2522),[14]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1331
