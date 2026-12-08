module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1183
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 314), (296, 310), (326, 324), (280, 258), (268, 270), (324, 326), (336, 338), (276, 266), (344, 350), (241, 250), (332, 334), (346, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1187,1210),[3]⟩,
  ⟨(1197,1204),[26]⟩,
  ⟨(1206,1238),[8]⟩,
  ⟨(1208,1228),[1]⟩,
  ⟨(1412,1435),[18]⟩,
  ⟨(1454,1480),[16]⟩,
  ⟨(1474,1488),[14]⟩,
  ⟨(1574,1588),[0]⟩,
  ⟨(1576,1579),[6]⟩,
  ⟨(1584,1598),[7]⟩,
  ⟨(1604,1622),[25]⟩,
  ⟨(1634,1636),[2]⟩,
  ⟨(1710,1747),[19]⟩,
  ⟨(1803,1818),[5]⟩,
  ⟨(1894,1910),[10]⟩,
  ⟨(1902,1914),[22]⟩,
  ⟨(2012,2019),[20]⟩,
  ⟨(2102,2113),[27]⟩,
  ⟨(2123,2136),[4]⟩,
  ⟨(2125,2126),[12]⟩,
  ⟨(2133,2146),[11]⟩,
  ⟨(2161,2162),[28]⟩,
  ⟨(2164,2166),[23]⟩,
  ⟨(2182,2184),[9]⟩,
  ⟨(2398,2419),[21]⟩,
  ⟨(2420,2452),[15]⟩,
  ⟨(2484,2505),[13]⟩,
  ⟨(2488,2532),[17]⟩,
  ⟨(2518,2522),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1183
