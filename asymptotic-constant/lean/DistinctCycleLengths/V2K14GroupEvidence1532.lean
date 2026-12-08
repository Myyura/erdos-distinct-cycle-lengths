module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1532
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 297), (275, 270), (321, 309), (296, 291), (303, 305), (299, 304), (342, 351), (265, 261), (289, 298), (288, 291), (315, 326), (354, 350)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1183),[3]⟩,
  ⟨(1184,1201),[26]⟩,
  ⟨(1187,1198),[1]⟩,
  ⟨(1242,1244),[8]⟩,
  ⟨(1423,1429),[14]⟩,
  ⟨(1449,1464),[18]⟩,
  ⟨(1478,1487),[16]⟩,
  ⟨(1522,1539),[25]⟩,
  ⟨(1542,1546),[7]⟩,
  ⟨(1598,1622),[6]⟩,
  ⟨(1606,1607),[2]⟩,
  ⟨(1612,1614),[0]⟩,
  ⟨(1791,1793),[22]⟩,
  ⟨(1820,1832),[5]⟩,
  ⟨(1823,1832),[10]⟩,
  ⟨(1848,1849),[19]⟩,
  ⟨(2053,2063),[20]⟩,
  ⟨(2079,2085),[23]⟩,
  ⟨(2083,2102),[11]⟩,
  ⟨(2105,2107),[28]⟩,
  ⟨(2111,2114),[27]⟩,
  ⟨(2132,2166),[12]⟩,
  ⟨(2141,2150),[9]⟩,
  ⟨(2155,2168),[4]⟩,
  ⟨(2428,2451),[24]⟩,
  ⟨(2429,2437),[21]⟩,
  ⟨(2441,2455),[15]⟩,
  ⟨(2456,2466),[13]⟩,
  ⟨(2486,2489),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1532
