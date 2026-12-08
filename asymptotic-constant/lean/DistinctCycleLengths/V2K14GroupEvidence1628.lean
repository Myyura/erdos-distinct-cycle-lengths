module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1628
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(143, 145), (337, 356), (339, 347), (333, 347), (340, 353), (272, 261), (271, 272), (258, 282), (283, 258), (283, 289), (296, 303), (291, 240), (260, 264), (284, 290), (281, 292)]
def word : Nat → Nat := fun i => (masks0_138[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(956,989),[26]⟩,
  ⟨(957,995),[0]⟩,
  ⟨(1097,1131),[25]⟩,
  ⟨(1108,1115),[2]⟩,
  ⟨(1120,1132),[38]⟩,
  ⟨(1503,1526),[1]⟩,
  ⟨(1510,1543),[14]⟩,
  ⟨(1623,1659),[37]⟩,
  ⟨(1632,1671),[24]⟩,
  ⟨(1633,1635),[7]⟩,
  ⟨(1635,1637),[3]⟩,
  ⟨(1899,1958),[15]⟩,
  ⟨(1911,1920),[27]⟩,
  ⟨(1914,1934),[8]⟩,
  ⟨(1918,1920),[4]⟩,
  ⟨(1918,1921),[9]⟩,
  ⟨(1918,1963),[19]⟩,
  ⟨(1920,1929),[5]⟩,
  ⟨(1925,1928),[31]⟩,
  ⟨(2034,2049),[13]⟩,
  ⟨(2043,2066),[23]⟩,
  ⟨(2158,2199),[36]⟩,
  ⟨(2182,2241),[16]⟩,
  ⟨(2184,2250),[17]⟩,
  ⟨(2189,2253),[39]⟩,
  ⟨(2194,2203),[28]⟩,
  ⟨(2196,2212),[29]⟩,
  ⟨(2199,2230),[6]⟩,
  ⟨(2201,2204),[10]⟩,
  ⟨(2201,2239),[43]⟩,
  ⟨(2204,2229),[32]⟩,
  ⟨(2206,2246),[21]⟩,
  ⟨(2208,2216),[33]⟩,
  ⟨(2219,2242),[20]⟩,
  ⟨(2463,2551),[18]⟩,
  ⟨(2472,2536),[40]⟩,
  ⟨(2474,2545),[41]⟩,
  ⟨(2475,2513),[30]⟩,
  ⟨(2489,2522),[45]⟩,
  ⟨(2489,2529),[22]⟩,
  ⟨(2491,2499),[34]⟩,
  ⟨(2502,2518),[44]⟩,
  ⟨(2569,2589),[12]⟩,
  ⟨(2569,2594),[35]⟩,
  ⟨(2753,2846),[42]⟩,
  ⟨(2772,2805),[46]⟩,
  ⟨(2980,2984),[11]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1628
