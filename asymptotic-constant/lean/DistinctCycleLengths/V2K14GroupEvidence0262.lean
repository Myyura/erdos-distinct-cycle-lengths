module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R262
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(227, 227), (288, 289), (296, 297), (296, 297), (296, 297), (293, 285), (296, 297), (299, 309), (296, 297), (296, 297), (296, 297), (296, 294)]
def word : Nat → Nat := fun i => (masks0_86[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1122),[14]⟩,
  ⟨(1115,1118),[6]⟩,
  ⟨(1168,1173),[3]⟩,
  ⟨(1184,1185),[13, 15]⟩,
  ⟨(1184,1188),[1]⟩,
  ⟨(1689,1696),[0, 2]⟩,
  ⟨(1692,1696),[10]⟩,
  ⟨(1702,1716),[16]⟩,
  ⟨(1707,1709),[4, 5]⟩,
  ⟨(1707,1712),[8, 18]⟩,
  ⟨(1759,1765),[9]⟩,
  ⟨(1771,1783),[19]⟩,
  ⟨(1771,1786),[22, 23]⟩,
  ⟨(1776,1779),[11, 17]⟩,
  ⟨(1776,1782),[25, 27]⟩,
  ⟨(2286,2288),[12]⟩,
  ⟨(2294,2307),[26]⟩,
  ⟨(2299,2303),[24]⟩,
  ⟨(2299,2306),[20]⟩,
  ⟨(2353,2357),[7]⟩,
  ⟨(2363,2377),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R262
