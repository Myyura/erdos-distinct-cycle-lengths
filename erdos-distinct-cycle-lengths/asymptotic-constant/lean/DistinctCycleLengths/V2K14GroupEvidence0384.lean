module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R384
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 285), (251, 247), (352, 353), (295, 294), (335, 334), (347, 343), (335, 332), (328, 328), (247, 245), (288, 289), (304, 304), (320, 322)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1170,1171),[1]⟩,
  ⟨(1194,1198),[26]⟩,
  ⟨(1195,1197),[8]⟩,
  ⟨(1232,1238),[3]⟩,
  ⟨(1497,1502),[14]⟩,
  ⟨(1509,1510),[7]⟩,
  ⟨(1542,1546),[25]⟩,
  ⟨(1544,1549),[18]⟩,
  ⟨(1558,1562),[2]⟩,
  ⟨(1590,1594),[6]⟩,
  ⟨(1603,1609),[16]⟩,
  ⟨(1623,1626),[0]⟩,
  ⟨(1697,1698),[10]⟩,
  ⟨(1848,1860),[22]⟩,
  ⟨(1899,1901),[19]⟩,
  ⟨(1907,1908),[5]⟩,
  ⟨(2035,2044),[11]⟩,
  ⟨(2088,2090),[28]⟩,
  ⟨(2104,2109),[23]⟩,
  ⟨(2109,2119),[9]⟩,
  ⟨(2141,2151),[12]⟩,
  ⟨(2149,2153),[20]⟩,
  ⟨(2151,2156),[27]⟩,
  ⟨(2152,2157),[4]⟩,
  ⟨(2401,2402),[21]⟩,
  ⟨(2434,2435),[13]⟩,
  ⟨(2524,2529),[24]⟩,
  ⟨(2553,2563),[15]⟩,
  ⟨(2561,2562),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R384
