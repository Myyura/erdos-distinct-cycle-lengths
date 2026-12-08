module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1622
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(137, 136), (329, 380), (331, 382), (355, 306), (357, 310), (298, 299), (289, 291), (275, 278), (275, 279), (275, 279), (252, 255), (275, 278)]
def word : Nat → Nat := fun i => (masks0_66[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(894,987),[14]⟩,
  ⟨(912,1017),[1]⟩,
  ⟨(1100,1114),[24]⟩,
  ⟨(1114,1123),[2]⟩,
  ⟨(1387,1394),[7]⟩,
  ⟨(1396,1404),[3]⟩,
  ⟨(1452,1537),[12]⟩,
  ⟨(1522,1630),[0]⟩,
  ⟨(1637,1647),[9]⟩,
  ⟨(1650,1661),[5]⟩,
  ⟨(1664,1676),[4, 19]⟩,
  ⟨(1664,1681),[25]⟩,
  ⟨(1669,1678),[8, 15]⟩,
  ⟨(1914,1929),[6, 21]⟩,
  ⟨(1923,1935),[10, 17]⟩,
  ⟨(1937,1950),[16]⟩,
  ⟨(1946,1960),[20]⟩,
  ⟨(2019,2101),[13]⟩,
  ⟨(2072,2188),[23]⟩,
  ⟨(2187,2203),[18]⟩,
  ⟨(2200,2217),[22]⟩,
  ⟨(2509,2526),[11]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1622
