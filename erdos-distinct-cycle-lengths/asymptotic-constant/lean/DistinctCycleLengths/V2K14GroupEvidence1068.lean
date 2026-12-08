module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1068
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 335), (272, 269), (278, 248), (312, 318), (284, 288), (354, 346), (284, 284), (323, 323), (244, 272), (325, 330), (337, 336), (325, 320)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1165,1198),[8]⟩,
  ⟨(1176,1209),[26]⟩,
  ⟨(1193,1229),[3]⟩,
  ⟨(1222,1228),[1]⟩,
  ⟨(1447,1457),[7]⟩,
  ⟨(1457,1496),[2]⟩,
  ⟨(1475,1500),[0]⟩,
  ⟨(1554,1567),[18]⟩,
  ⟨(1583,1597),[25]⟩,
  ⟨(1590,1591),[14]⟩,
  ⟨(1610,1611),[16]⟩,
  ⟨(1616,1625),[6]⟩,
  ⟨(1742,1755),[22]⟩,
  ⟨(1819,1850),[10]⟩,
  ⟨(1853,1863),[19]⟩,
  ⟨(1883,1907),[5]⟩,
  ⟨(2011,2015),[9]⟩,
  ⟨(2098,2104),[28]⟩,
  ⟨(2108,2116),[27]⟩,
  ⟨(2112,2131),[20]⟩,
  ⟨(2120,2154),[11]⟩,
  ⟨(2131,2153),[23]⟩,
  ⟨(2140,2174),[12]⟩,
  ⟨(2172,2173),[4]⟩,
  ⟨(2396,2432),[15]⟩,
  ⟨(2432,2433),[24]⟩,
  ⟨(2504,2505),[13]⟩,
  ⟨(2507,2515),[21]⟩,
  ⟨(2510,2542),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1068
