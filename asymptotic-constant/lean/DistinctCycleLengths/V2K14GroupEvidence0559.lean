module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R559
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 301), (299, 303), (324, 326), (285, 291), (299, 300), (316, 312), (297, 298), (302, 304), (324, 317), (303, 300), (312, 309), (307, 306)]
def word : Nat → Nat := fun i => (masks0_68[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1211,1213),[1]⟩,
  ⟨(1214,1215),[8]⟩,
  ⟨(1219,1226),[26]⟩,
  ⟨(1241,1242),[3]⟩,
  ⟨(1503,1511),[14]⟩,
  ⟨(1514,1516),[16]⟩,
  ⟨(1515,1522),[18]⟩,
  ⟨(1525,1535),[6]⟩,
  ⟨(1528,1531),[0]⟩,
  ⟨(1531,1533),[7]⟩,
  ⟨(1539,1542),[2]⟩,
  ⟨(1548,1561),[25]⟩,
  ⟨(1793,1799),[19]⟩,
  ⟨(1827,1828),[10]⟩,
  ⟨(1848,1855),[5]⟩,
  ⟨(1860,1862),[22]⟩,
  ⟨(2120,2122),[4]⟩,
  ⟨(2122,2125),[11]⟩,
  ⟨(2124,2133),[20]⟩,
  ⟨(2127,2136),[12]⟩,
  ⟨(2140,2144),[9]⟩,
  ⟨(2143,2148),[23]⟩,
  ⟨(2154,2160),[27]⟩,
  ⟨(2165,2171),[28]⟩,
  ⟨(2406,2412),[21]⟩,
  ⟨(2429,2440),[15]⟩,
  ⟨(2444,2447),[17]⟩,
  ⟨(2462,2472),[13]⟩,
  ⟨(2467,2475),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R559
