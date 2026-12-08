module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1150
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 272), (334, 284), (322, 321), (320, 329), (326, 328), (302, 312), (326, 303), (367, 317), (250, 268), (288, 300), (303, 333), (309, 328)]
def word : Nat → Nat := fun i => (masks0_76[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1164,1241),[10]⟩,
  ⟨(1188,1231),[26]⟩,
  ⟨(1200,1222),[3]⟩,
  ⟨(1217,1233),[1]⟩,
  ⟨(1488,1534),[7]⟩,
  ⟨(1514,1593),[14]⟩,
  ⟨(1534,1613),[18]⟩,
  ⟨(1552,1553),[0]⟩,
  ⟨(1569,1588),[4]⟩,
  ⟨(1569,1594),[2]⟩,
  ⟨(1570,1572),[23]⟩,
  ⟨(1618,1619),[16]⟩,
  ⟨(1791,1792),[8]⟩,
  ⟨(1810,1855),[22]⟩,
  ⟨(1893,1895),[5, 21]⟩,
  ⟨(2068,2090),[11]⟩,
  ⟨(2099,2137),[9]⟩,
  ⟨(2115,2173),[13]⟩,
  ⟨(2131,2153),[25]⟩,
  ⟨(2132,2134),[27]⟩,
  ⟨(2149,2150),[6]⟩,
  ⟨(2151,2173),[28]⟩,
  ⟨(2178,2183),[20]⟩,
  ⟨(2444,2522),[19]⟩,
  ⟨(2451,2470),[12]⟩,
  ⟨(2483,2548),[24]⟩,
  ⟨(2515,2519),[17]⟩,
  ⟨(2522,2606),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1150
