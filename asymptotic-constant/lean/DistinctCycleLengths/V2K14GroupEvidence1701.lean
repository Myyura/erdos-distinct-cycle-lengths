module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1701
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 293), (292, 293), (316, 317), (292, 293), (316, 317), (292, 293), (316, 317), (292, 293), (292, 293), (292, 293), (292, 293), (316, 317), (292, 293), (292, 293), (316, 317), (316, 317), (292, 293), (292, 293)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1484,1489),[2, 14, 51, 86]⟩,
  ⟨(1508,1513),[1, 3, 9, 60]⟩,
  ⟨(1776,1782),[0, 17]⟩,
  ⟨(1800,1806),[7, 18, 29, 37, 56, 83]⟩,
  ⟨(1824,1830),[25, 57, 91, 106]⟩,
  ⟨(2092,2099),[28, 31, 33, 69]⟩,
  ⟨(2116,2123),[4, 19, 21, 59]⟩,
  ⟨(2360,2368),[36, 46]⟩,
  ⟨(2384,2392),[79, 90]⟩,
  ⟨(2408,2416),[6, 8, 16, 23, 52, 62, 72, 84]⟩,
  ⟨(2432,2440),[5]⟩,
  ⟨(2652,2661),[10, 32, 44, 68]⟩,
  ⟨(2676,2685),[15, 20, 40, 85]⟩,
  ⟨(2700,2709),[27, 41, 61, 65, 76, 93, 101, 102]⟩,
  ⟨(2724,2733),[11, 39, 58, 87, 92, 94, 103, 108]⟩,
  ⟨(2968,2978),[24, 35, 71]⟩,
  ⟨(2992,3002),[13, 30, 38, 48, 70, 99]⟩,
  ⟨(3016,3026),[26, 42, 53, 63, 73, 89, 100, 105, 107]⟩,
  ⟨(3040,3050),[64, 80]⟩,
  ⟨(3260,3271),[45, 50]⟩,
  ⟨(3284,3295),[34, 49]⟩,
  ⟨(3308,3319),[22, 55, 75, 77, 82, 97]⟩,
  ⟨(3332,3343),[12, 54, 66, 74, 81, 88]⟩,
  ⟨(3504,3516),[47]⟩,
  ⟨(3576,3588),[43, 67, 78, 98]⟩,
  ⟨(3624,3636),[96, 104]⟩,
  ⟨(3648,3660),[95]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1701
