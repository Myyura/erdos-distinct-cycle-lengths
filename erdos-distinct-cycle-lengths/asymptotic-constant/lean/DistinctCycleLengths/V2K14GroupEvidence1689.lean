module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1689
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 292), (291, 292), (315, 316), (291, 292), (315, 316), (291, 292), (315, 316), (291, 292), (291, 292), (291, 292), (291, 292), (315, 316), (291, 292), (291, 292), (315, 316), (315, 316), (291, 292), (291, 292)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1479,1484),[2, 14, 51, 86]⟩,
  ⟨(1503,1508),[1, 3, 9, 60]⟩,
  ⟨(1770,1776),[0, 17]⟩,
  ⟨(1794,1800),[7, 18, 29, 37, 56, 83]⟩,
  ⟨(1818,1824),[25, 57, 91, 106]⟩,
  ⟨(2085,2092),[28, 31, 33, 69]⟩,
  ⟨(2109,2116),[4, 19, 21, 59]⟩,
  ⟨(2352,2360),[36, 46]⟩,
  ⟨(2376,2384),[79, 90]⟩,
  ⟨(2400,2408),[6, 8, 16, 23, 52, 62, 72, 84]⟩,
  ⟨(2424,2432),[5]⟩,
  ⟨(2643,2652),[10, 32, 44, 68]⟩,
  ⟨(2667,2676),[15, 20, 40, 85]⟩,
  ⟨(2691,2700),[27, 41, 61, 65, 76, 93, 101, 102]⟩,
  ⟨(2715,2724),[11, 39, 58, 87, 92, 94, 103, 108]⟩,
  ⟨(2958,2968),[24, 35, 71]⟩,
  ⟨(2982,2992),[13, 30, 38, 48, 70, 99]⟩,
  ⟨(3006,3016),[26, 42, 53, 63, 73, 89, 100, 105, 107]⟩,
  ⟨(3030,3040),[64, 80]⟩,
  ⟨(3249,3260),[45, 50]⟩,
  ⟨(3273,3284),[34, 49]⟩,
  ⟨(3297,3308),[22, 55, 75, 77, 82, 97]⟩,
  ⟨(3321,3332),[12, 54, 66, 74, 81, 88]⟩,
  ⟨(3492,3504),[47]⟩,
  ⟨(3564,3576),[43, 67, 78, 98]⟩,
  ⟨(3612,3624),[96, 104]⟩,
  ⟨(3636,3648),[95]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1689
