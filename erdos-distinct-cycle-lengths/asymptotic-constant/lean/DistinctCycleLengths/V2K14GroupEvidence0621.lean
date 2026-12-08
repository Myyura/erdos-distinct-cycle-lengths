module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R621
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 303), (279, 280), (267, 266), (279, 280), (279, 280), (263, 263), (279, 280), (291, 291), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (287, 288)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1106),[6]⟩,
  ⟨(1108,1111),[0]⟩,
  ⟨(1128,1129),[12]⟩,
  ⟨(1128,1131),[3, 28]⟩,
  ⟨(1403,1406),[26]⟩,
  ⟨(1403,1408),[25]⟩,
  ⟨(1654,1657),[7]⟩,
  ⟨(1674,1680),[32]⟩,
  ⟨(1678,1682),[29]⟩,
  ⟨(1698,1700),[15]⟩,
  ⟨(1698,1703),[18]⟩,
  ⟨(1925,1929),[16, 40]⟩,
  ⟨(1937,1940),[42]⟩,
  ⟨(1937,1943),[24, 46]⟩,
  ⟨(1949,1952),[34]⟩,
  ⟨(1949,1954),[17, 49]⟩,
  ⟨(1961,1966),[4]⟩,
  ⟨(1961,1968),[47]⟩,
  ⟨(1973,1977),[1, 11, 30, 35]⟩,
  ⟨(1973,1979),[21, 50]⟩,
  ⟨(1985,1988),[9]⟩,
  ⟨(1985,1991),[5, 27]⟩,
  ⟨(1997,2002),[2]⟩,
  ⟨(2224,2228),[36]⟩,
  ⟨(2224,2231),[33]⟩,
  ⟨(2244,2249),[44]⟩,
  ⟨(2248,2254),[19]⟩,
  ⟨(2268,2274),[22]⟩,
  ⟨(2495,2500),[13]⟩,
  ⟨(2507,2512),[10]⟩,
  ⟨(2507,2514),[20, 41]⟩,
  ⟨(2519,2523),[8, 37]⟩,
  ⟨(2519,2525),[14, 43]⟩,
  ⟨(2543,2548),[38]⟩,
  ⟨(2555,2562),[31]⟩,
  ⟨(2770,2777),[39]⟩,
  ⟨(2794,2800),[45]⟩,
  ⟨(2814,2823),[51]⟩,
  ⟨(2818,2825),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R621
