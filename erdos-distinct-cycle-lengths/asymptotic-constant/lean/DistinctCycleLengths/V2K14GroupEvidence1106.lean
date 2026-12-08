module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1106
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(140, 141), (148, 149), (136, 131), (132, 133), (160, 149), (168, 163), (152, 153), (152, 153), (156, 157), (172, 173), (164, 165), (156, 157)]
def word : Nat → Nat := fun i => (masks0_71[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1216),[0]⟩,
  ⟨(1208,1224),[1]⟩,
  ⟨(1216,1232),[19]⟩,
  ⟨(1232,1240),[23]⟩,
  ⟨(1422,1424),[15]⟩,
  ⟨(1438,1440),[8]⟩,
  ⟨(1486,1488),[7]⟩,
  ⟨(1494,1520),[3]⟩,
  ⟨(1534,1560),[9]⟩,
  ⟨(1542,1544),[5]⟩,
  ⟨(1622,1624),[6, 27]⟩,
  ⟨(1812,1824),[22]⟩,
  ⟨(1812,1848),[2]⟩,
  ⟨(1816,1828),[20]⟩,
  ⟨(1844,1856),[12]⟩,
  ⟨(2066,2088),[17]⟩,
  ⟨(2082,2104),[10]⟩,
  ⟨(2096,2098),[16]⟩,
  ⟨(2122,2144),[26]⟩,
  ⟨(2146,2168),[18]⟩,
  ⟨(2168,2170),[28]⟩,
  ⟨(2170,2192),[4, 25]⟩,
  ⟨(2416,2448),[11]⟩,
  ⟨(2424,2456),[24]⟩,
  ⟨(2432,2440),[13, 21]⟩,
  ⟨(2440,2456),[14]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1106
