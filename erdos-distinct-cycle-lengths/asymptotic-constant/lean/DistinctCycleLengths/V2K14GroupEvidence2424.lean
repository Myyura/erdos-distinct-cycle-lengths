module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2424
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 315), (290, 291), (314, 315), (290, 291), (290, 291), (290, 291), (314, 315), (290, 291), (290, 291), (314, 315), (290, 291), (314, 315), (290, 291), (290, 291), (290, 291), (314, 315), (314, 315), (290, 291), (290, 291), (290, 291), (290, 291)]
def word : Nat → Nat := fun i => (masks1_53[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1474,1479),[117]⟩,
  ⟨(1498,1503),[3, 14, 72, 83, 107]⟩,
  ⟨(1764,1770),[56, 112, 140]⟩,
  ⟨(1788,1794),[7, 20, 34, 102]⟩,
  ⟨(1812,1818),[0, 1]⟩,
  ⟨(2030,2037),[13]⟩,
  ⟨(2054,2061),[108]⟩,
  ⟨(2078,2085),[6, 21, 30, 37, 62, 88, 101, 115]⟩,
  ⟨(2102,2109),[4, 5, 15, 28, 36, 71, 109, 144]⟩,
  ⟨(2344,2352),[120, 170]⟩,
  ⟨(2368,2376),[57, 58, 75, 122, 185]⟩,
  ⟨(2392,2400),[9, 18, 124, 187, 204]⟩,
  ⟨(2416,2424),[44, 95, 111]⟩,
  ⟨(2634,2643),[158, 164]⟩,
  ⟨(2682,2691),[12, 60, 84, 127, 132, 172, 194, 200]⟩,
  ⟨(2706,2715),[17, 29, 199]⟩,
  ⟨(2730,2739),[16]⟩,
  ⟨(2948,2958),[10, 27, 40, 65, 81, 87, 94, 114, 121]⟩,
  ⟨(2972,2982),[8, 35, 49, 64, 77, 86, 113, 119, 123, 130, 134, 137, 162, 166, 181]⟩,
  ⟨(2996,3006),[2, 41, 50, 76, 98, 118, 129, 136, 141, 142]⟩,
  ⟨(3020,3030),[19, 32, 39, 43, 74, 96, 97, 103]⟩,
  ⟨(3214,3225),[139, 180]⟩,
  ⟨(3238,3249),[61, 70, 79, 133, 159]⟩,
  ⟨(3262,3273),[11, 23, 48, 63, 78, 89, 116, 128, 147, 161, 189, 190]⟩,
  ⟨(3286,3297),[38, 47, 55, 73, 106, 110, 126, 145, 146, 153, 160, 173, 188, 192]⟩,
  ⟨(3310,3321),[22, 31, 90, 99, 100, 105, 138, 155, 201]⟩,
  ⟨(3504,3516),[163]⟩,
  ⟨(3528,3540),[66, 168]⟩,
  ⟨(3552,3564),[26, 42, 82, 92, 176, 186, 198]⟩,
  ⟨(3576,3588),[33, 51, 135, 156, 171, 206]⟩,
  ⟨(3600,3612),[25, 45, 59, 93, 143, 150, 197]⟩,
  ⟨(3624,3636),[125, 203]⟩,
  ⟨(3818,3831),[69, 184]⟩,
  ⟨(3842,3855),[175, 183]⟩,
  ⟨(3866,3879),[24, 54, 85, 91, 148, 165, 174, 178, 179, 191]⟩,
  ⟨(3890,3903),[53, 68, 149, 177, 193]⟩,
  ⟨(3914,3927),[131, 154, 195, 202]⟩,
  ⟨(3938,3951),[46]⟩,
  ⟨(4084,4098),[169]⟩,
  ⟨(4132,4146),[67, 152]⟩,
  ⟨(4156,4170),[167, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x5fefffffffffdf7ffffffffffefffffeffffffefffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4180,4194),[80, 205]⟩,
  ⟨(4204,4218),[104, 151, 157, 196]⟩,
  ⟨(4228,4242),[52]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x5fefffffffffdf7ffffffffffefffffeffffffefffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 207 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2424
