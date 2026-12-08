module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R994
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 299), (284, 252), (290, 317), (268, 296), (277, 283), (298, 306), (370, 354), (264, 268), (315, 322), (285, 291), (322, 330), (358, 340)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1157,1166),[3]⟩,
  ⟨(1164,1176),[1]⟩,
  ⟨(1218,1241),[8]⟩,
  ⟨(1234,1235),[26]⟩,
  ⟨(1400,1471),[18]⟩,
  ⟨(1407,1421),[14]⟩,
  ⟨(1429,1483),[16]⟩,
  ⟨(1536,1588),[7]⟩,
  ⟨(1557,1566),[25]⟩,
  ⟨(1588,1593),[0]⟩,
  ⟨(1593,1624),[2]⟩,
  ⟨(1621,1633),[6]⟩,
  ⟨(1765,1826),[5]⟩,
  ⟨(1819,1821),[22]⟩,
  ⟨(1822,1832),[19]⟩,
  ⟨(1839,1840),[10]⟩,
  ⟨(1990,2037),[20]⟩,
  ⟨(2070,2089),[23]⟩,
  ⟨(2082,2120),[27]⟩,
  ⟨(2113,2120),[11]⟩,
  ⟨(2118,2120),[28]⟩,
  ⟨(2125,2165),[4]⟩,
  ⟨(2126,2154),[9]⟩,
  ⟨(2135,2182),[12]⟩,
  ⟨(2409,2416),[15]⟩,
  ⟨(2429,2479),[24]⟩,
  ⟨(2429,2501),[13]⟩,
  ⟨(2430,2444),[21]⟩,
  ⟨(2463,2510),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R994
