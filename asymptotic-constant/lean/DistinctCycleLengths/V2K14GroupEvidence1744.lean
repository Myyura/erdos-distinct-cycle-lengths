module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1744
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 278), (278, 279), (278, 278), (278, 279), (278, 279), (278, 278), (274, 275), (278, 278), (278, 279), (278, 274), (278, 278), (278, 279), (278, 279), (278, 278), (278, 279), (278, 279), (278, 278), (278, 278), (278, 279), (279, 278), (278, 279)]
def word : Nat → Nat := fun i => (masks1_92[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1114),[50, 72, 125]⟩,
  ⟨(1112,1116),[0]⟩,
  ⟨(1113,1115),[6]⟩,
  ⟨(1387,1389),[1]⟩,
  ⟨(1389,1390),[11]⟩,
  ⟨(1664,1666),[21]⟩,
  ⟨(1665,1668),[87]⟩,
  ⟨(1668,1670),[28, 147]⟩,
  ⟨(1669,1673),[5]⟩,
  ⟨(1942,1948),[3, 4]⟩,
  ⟨(1943,1945),[51]⟩,
  ⟨(1943,1947),[2]⟩,
  ⟨(1945,1946),[130]⟩,
  ⟨(1946,1947),[9, 10, 12]⟩,
  ⟨(2220,2221),[7]⟩,
  ⟨(2220,2224),[43, 65, 80, 94, 118, 140]⟩,
  ⟨(2221,2223),[27]⟩,
  ⟨(2223,2224),[14, 36, 58, 88, 111, 133, 155]⟩,
  ⟨(2224,2226),[101]⟩,
  ⟨(2498,2499),[16, 17, 18, 89, 90, 91, 113, 114, 115, 135, 136, 137]⟩,
  ⟨(2498,2504),[53, 54]⟩,
  ⟨(2499,2501),[29]⟩,
  ⟨(2499,2503),[52]⟩,
  ⟨(2501,2502),[152]⟩,
  ⟨(2502,2503),[128, 129, 131]⟩,
  ⟨(2502,2506),[24, 25, 46, 47, 68, 69, 97, 98]⟩,
  ⟨(2503,2505),[22, 44, 66, 95]⟩,
  ⟨(2776,2777),[55, 126]⟩,
  ⟨(2776,2779),[8]⟩,
  ⟨(2776,2782),[162]⟩,
  ⟨(2777,2778),[13]⟩,
  ⟨(2777,2781),[26, 49, 71, 86, 100, 124, 146]⟩,
  ⟨(2780,2781),[15, 37, 59, 73, 93, 112, 134, 156]⟩,
  ⟨(3054,3057),[19, 40, 62, 77, 92, 116, 138, 159]⟩,
  ⟨(3054,3060),[31, 32]⟩,
  ⟨(3055,3056),[38, 39, 60, 61, 75, 76, 157, 158]⟩,
  ⟨(3055,3057),[102]⟩,
  ⟨(3055,3059),[30]⟩,
  ⟨(3057,3058),[108]⟩,
  ⟨(3058,3059),[150, 151, 153]⟩,
  ⟨(3058,3064),[83, 84, 121, 122, 143, 144, 165, 166]⟩,
  ⟨(3059,3063),[23, 45, 67, 81, 96, 119, 141, 163]⟩,
  ⟨(3332,3333),[33, 148, 169]⟩,
  ⟨(3332,3335),[56, 127]⟩,
  ⟨(3333,3334),[57, 132]⟩,
  ⟨(3333,3339),[48, 70, 85, 99, 123, 145, 168]⟩,
  ⟨(3336,3339),[74]⟩,
  ⟨(3337,3338),[20, 42, 64, 117, 139, 161]⟩,
  ⟨(3610,3615),[41, 63, 78, 160]⟩,
  ⟨(3610,3616),[104, 105]⟩,
  ⟨(3611,3615),[103]⟩,
  ⟨(3614,3615),[106, 107, 109]⟩,
  ⟨(3615,3621),[82, 120, 142, 164]⟩,
  ⟨(3888,3889),[110]⟩,
  ⟨(3888,3891),[34, 149, 170]⟩,
  ⟨(3889,3890),[35, 154, 171]⟩,
  ⟨(3889,3897),[167]⟩,
  ⟨(3893,3896),[79]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 172 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 172 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1744
