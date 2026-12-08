module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1374
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(254, 255), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1116),[12]⟩,
  ⟨(1144,1148),[0, 3, 6, 28]⟩,
  ⟨(1398,1403),[26]⟩,
  ⟨(1430,1435),[25]⟩,
  ⟨(1684,1690),[15, 18]⟩,
  ⟨(1716,1722),[7, 29, 32]⟩,
  ⟨(1970,1977),[1, 2, 4, 5, 9, 11, 27, 30, 34, 35]⟩,
  ⟨(2002,2009),[16, 17, 21, 24, 40, 42, 46, 47, 49, 50]⟩,
  ⟨(2256,2264),[19, 22, 44]⟩,
  ⟨(2288,2296),[33, 36]⟩,
  ⟨(2542,2551),[8, 10, 31, 37, 38]⟩,
  ⟨(2574,2583),[13, 14, 20, 41, 43]⟩,
  ⟨(2828,2838),[23, 45, 48, 51]⟩,
  ⟨(2860,2870),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1374
