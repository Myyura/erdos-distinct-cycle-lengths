module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1115
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(279, 274), (282, 278), (282, 278), (282, 278), (282, 278), (279, 274), (270, 278), (274, 274), (282, 278), (282, 278), (279, 274), (270, 266), (294, 302), (282, 278), (279, 298)]
def word : Nat → Nat := fun i => (masks0_124[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1110),[14]⟩,
  ⟨(1108,1120),[1]⟩,
  ⟨(1108,1125),[26]⟩,
  ⟨(1116,1117),[23]⟩,
  ⟨(1122,1128),[0]⟩,
  ⟨(1395,1398),[36]⟩,
  ⟨(1407,1410),[3]⟩,
  ⟨(1664,1677),[40]⟩,
  ⟨(1669,1672),[11]⟩,
  ⟨(1676,1689),[24]⟩,
  ⟨(1678,1680),[2]⟩,
  ⟨(1680,1683),[27]⟩,
  ⟨(1922,1936),[19]⟩,
  ⟨(1922,1948),[7]⟩,
  ⟨(1926,1944),[21]⟩,
  ⟨(1926,1951),[33]⟩,
  ⟨(1926,1956),[9]⟩,
  ⟨(1930,1959),[35]⟩,
  ⟨(1941,1946),[50]⟩,
  ⟨(1944,1950),[22]⟩,
  ⟨(1950,1951),[34]⟩,
  ⟨(1950,1956),[10]⟩,
  ⟨(1958,1977),[15]⟩,
  ⟨(1960,1982),[32]⟩,
  ⟨(1962,1963),[5]⟩,
  ⟨(1962,1968),[29]⟩,
  ⟨(1962,1980),[43]⟩,
  ⟨(1963,1986),[6]⟩,
  ⟨(1968,1986),[30]⟩,
  ⟨(1971,1990),[4]⟩,
  ⟨(1972,1982),[46]⟩,
  ⟨(1980,1986),[44]⟩,
  ⟨(2232,2236),[37]⟩,
  ⟨(2232,2239),[28]⟩,
  ⟨(2232,2241),[12]⟩,
  ⟨(2235,2236),[41]⟩,
  ⟨(2247,2248),[25]⟩,
  ⟨(2474,2497),[47]⟩,
  ⟨(2478,2505),[49]⟩,
  ⟨(2497,2498),[48]⟩,
  ⟨(2500,2502),[20]⟩,
  ⟨(2502,2512),[8]⟩,
  ⟨(2510,2533),[17]⟩,
  ⟨(2514,2524),[31]⟩,
  ⟨(2514,2536),[45]⟩,
  ⟨(2533,2534),[18]⟩,
  ⟨(2538,2541),[16]⟩,
  ⟨(2788,2791),[42]⟩,
  ⟨(2792,2808),[39]⟩,
  ⟨(2794,2804),[38]⟩,
  ⟨(2799,2804),[13]⟩,
  ⟨(2800,2808),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1115
