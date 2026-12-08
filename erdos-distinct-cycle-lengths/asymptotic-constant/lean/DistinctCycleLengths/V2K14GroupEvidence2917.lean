module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2917
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 289), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (289, 289), (274, 275), (289, 289), (274, 275), (289, 289), (274, 275), (274, 275), (274, 275), (274, 275), (289, 289), (289, 289), (289, 289)]
def word : Nat → Nat := fun i => (masks1_129[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1111,1114),[84, 106]⟩,
  ⟨(1126,1128),[0, 2, 5, 64, 94]⟩,
  ⟨(1659,1664),[14, 83]⟩,
  ⟨(1674,1678),[1, 4, 95]⟩,
  ⟨(1689,1692),[51, 136]⟩,
  ⟨(1933,1939),[6, 26]⟩,
  ⟨(2207,2214),[15, 82]⟩,
  ⟨(2222,2228),[3, 96]⟩,
  ⟨(2237,2242),[50, 52]⟩,
  ⟨(2252,2256),[126]⟩,
  ⟨(2481,2489),[65, 85]⟩,
  ⟨(2496,2503),[18, 19, 20, 22, 40, 41, 42, 44, 56, 57, 58, 60, 73, 74, 75, 77, 107, 127, 137, 153]⟩,
  ⟨(2511,2517),[7, 8, 9, 10, 11, 12, 27, 28, 29, 30, 31, 32, 98, 99, 100, 102, 115, 116, 117, 119]⟩,
  ⟨(2755,2764),[16, 81]⟩,
  ⟨(2770,2778),[97]⟩,
  ⟨(2785,2792),[49, 53]⟩,
  ⟨(2800,2806),[37, 125]⟩,
  ⟨(3059,3067),[66, 67, 68, 69, 70, 71, 86, 87, 88, 89, 90, 91, 145, 146, 147, 149, 162, 163, 164, 166]⟩,
  ⟨(3074,3081),[21, 23, 24, 25, 43, 45, 46, 47, 59, 61, 62, 63, 76, 78, 79, 80, 108, 109, 110, 111, 112, 113, 128, 129, 130, 131, 132, 133, 138, 139, 140, 141, 142, 143, 154, 155, 156, 157, 158, 159]⟩,
  ⟨(3089,3095),[13, 33, 101, 103, 104, 105, 118, 120, 121, 122]⟩,
  ⟨(3303,3314),[17, 161]⟩,
  ⟨(3333,3342),[48, 54]⟩,
  ⟨(3348,3356),[35, 38, 124]⟩,
  ⟨(3637,3645),[72, 92, 148, 150, 151, 152, 165, 167, 168, 169]⟩,
  ⟨(3652,3659),[114, 134, 144, 160]⟩,
  ⟨(3836,3850),[93]⟩,
  ⟨(3881,3892),[55, 135]⟩,
  ⟨(3896,3906),[34, 36, 39, 123]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 170 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 170 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2917
