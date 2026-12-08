module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R917
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 277), (270, 271), (294, 295), (283, 279), (294, 295), (318, 322), (294, 295), (307, 303), (282, 287), (270, 271), (297, 297), (270, 271), (270, 271), (302, 303), (270, 271)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1132),[6]⟩,
  ⟨(1148,1154),[3]⟩,
  ⟨(1161,1164),[12, 28]⟩,
  ⟨(1164,1175),[0]⟩,
  ⟨(1409,1413),[25]⟩,
  ⟨(1417,1420),[26]⟩,
  ⟨(1701,1706),[18, 32]⟩,
  ⟨(1704,1717),[7]⟩,
  ⟨(1722,1727),[15]⟩,
  ⟨(1761,1765),[29]⟩,
  ⟨(1945,1951),[27, 35]⟩,
  ⟨(1966,1971),[47, 50]⟩,
  ⟨(1976,1983),[5, 11]⟩,
  ⟨(1997,2003),[17]⟩,
  ⟨(1999,2002),[2, 9]⟩,
  ⟨(2005,2010),[30, 34]⟩,
  ⟨(2012,2026),[4]⟩,
  ⟨(2019,2023),[21]⟩,
  ⟨(2026,2030),[40, 42, 46, 49]⟩,
  ⟨(2033,2046),[16, 24]⟩,
  ⟨(2038,2042),[1]⟩,
  ⟨(2264,2267),[22]⟩,
  ⟨(2274,2280),[44]⟩,
  ⟨(2277,2291),[19]⟩,
  ⟨(2301,2307),[33, 36]⟩,
  ⟨(2533,2541),[31, 38]⟩,
  ⟨(2554,2561),[41, 43]⟩,
  ⟨(2593,2600),[37]⟩,
  ⟨(2600,2616),[10]⟩,
  ⟨(2609,2611),[14]⟩,
  ⟨(2626,2632),[8]⟩,
  ⟨(2647,2652),[13, 20]⟩,
  ⟨(2814,2822),[51]⟩,
  ⟨(2841,2849),[39]⟩,
  ⟨(2843,2849),[23]⟩,
  ⟨(2874,2881),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R917
