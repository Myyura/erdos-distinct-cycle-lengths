module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1749
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 272), (271, 272), (303, 304), (271, 272), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304)]
def word : Nat → Nat := fun i => (masks1_8[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1451,1456),[0, 3]⟩,
  ⟨(1483,1488),[2, 18, 29]⟩,
  ⟨(1515,1520),[8, 50, 59, 84]⟩,
  ⟨(1722,1728),[14]⟩,
  ⟨(1754,1760),[7, 55]⟩,
  ⟨(1786,1792),[1, 22, 57]⟩,
  ⟨(1818,1824),[21, 92, 106]⟩,
  ⟨(2025,2032),[36, 58]⟩,
  ⟨(2089,2096),[5, 15, 25, 82, 89]⟩,
  ⟨(2121,2128),[27, 70]⟩,
  ⟨(2328,2336),[6, 30]⟩,
  ⟨(2360,2368),[4, 51, 85]⟩,
  ⟨(2392,2400),[9, 19, 26, 32, 37, 40, 61, 67, 83, 86]⟩,
  ⟨(2424,2432),[34, 45, 76]⟩,
  ⟨(2631,2640),[23, 71]⟩,
  ⟨(2663,2672),[11, 17, 20, 31, 44, 56, 91, 102]⟩,
  ⟨(2695,2704),[10, 33, 60, 64, 78, 104, 108]⟩,
  ⟨(2727,2736),[43, 100]⟩,
  ⟨(2934,2944),[63, 93, 105]⟩,
  ⟨(2966,2976),[16, 24, 28, 39, 62, 69, 73, 99]⟩,
  ⟨(2998,3008),[13, 53, 72, 74, 90, 98, 107]⟩,
  ⟨(3237,3248),[12, 54, 87]⟩,
  ⟨(3269,3280),[35, 38, 48, 52, 77, 80, 88, 96]⟩,
  ⟨(3301,3312),[41, 46, 65, 68, 75, 94, 101]⟩,
  ⟨(3540,3552),[49, 79]⟩,
  ⟨(3572,3584),[42, 81, 95, 97, 103]⟩,
  ⟨(3604,3616),[47, 66]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 109 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 109 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1749
