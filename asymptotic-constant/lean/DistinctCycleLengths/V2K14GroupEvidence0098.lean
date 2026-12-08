module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R98
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(338, 339), (272, 270), (290, 291), (146, 147), (290, 291), (266, 267), (338, 339), (338, 339), (270, 269), (266, 267), (338, 339), (266, 267), (290, 291), (294, 293), (266, 267)]
def word : Nat → Nat := fun i => (masks0_160[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(966,969),[14]⟩,
  ⟨(970,971),[1]⟩,
  ⟨(1116,1118),[3, 13]⟩,
  ⟨(1118,1119),[23]⟩,
  ⟨(1498,1503),[11]⟩,
  ⟨(1504,1506),[35]⟩,
  ⟨(1624,1628),[36]⟩,
  ⟨(1626,1629),[6]⟩,
  ⟨(1652,1654),[9]⟩,
  ⟨(1654,1655),[26]⟩,
  ⟨(1910,1917),[41]⟩,
  ⟨(1914,1919),[24, 45]⟩,
  ⟨(1916,1920),[4, 19]⟩,
  ⟨(1918,1921),[37]⟩,
  ⟨(1920,1922),[0, 8]⟩,
  ⟨(2034,2039),[7]⟩,
  ⟨(2040,2042),[38]⟩,
  ⟨(2190,2191),[32]⟩,
  ⟨(2200,2208),[29, 39]⟩,
  ⟨(2204,2210),[33, 43]⟩,
  ⟨(2206,2211),[17]⟩,
  ⟨(2208,2212),[25, 46]⟩,
  ⟨(2210,2213),[5, 10, 15, 20]⟩,
  ⟨(2214,2215),[2]⟩,
  ⟨(2490,2499),[27]⟩,
  ⟨(2494,2501),[31, 40]⟩,
  ⟨(2498,2503),[34]⟩,
  ⟨(2500,2504),[18, 21]⟩,
  ⟨(2504,2506),[12, 16]⟩,
  ⟨(2572,2576),[30]⟩,
  ⟨(2576,2578),[44]⟩,
  ⟨(2784,2792),[28]⟩,
  ⟨(2794,2797),[22]⟩,
  ⟨(2958,2963),[42]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R98
