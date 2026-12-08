module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1242
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 270), (265, 269), (312, 293), (265, 269), (288, 293), (320, 325), (288, 293), (288, 293), (283, 276), (301, 293), (308, 312), (289, 269), (265, 269), (296, 301), (253, 269)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1106,1124),[3]⟩,
  ⟨(1124,1154),[6]⟩,
  ⟨(1144,1163),[0]⟩,
  ⟨(1163,1168),[28]⟩,
  ⟨(1168,1173),[12]⟩,
  ⟨(1411,1420),[25]⟩,
  ⟨(1416,1426),[26]⟩,
  ⟨(1698,1701),[32]⟩,
  ⟨(1701,1722),[7]⟩,
  ⟨(1703,1706),[15, 18]⟩,
  ⟨(1746,1774),[29]⟩,
  ⟨(1920,1939),[27]⟩,
  ⟨(1920,1964),[2, 5]⟩,
  ⟨(1939,1968),[35]⟩,
  ⟨(1964,1968),[9, 11]⟩,
  ⟨(1981,1987),[47, 50]⟩,
  ⟨(1982,2003),[1, 4]⟩,
  ⟨(1987,2006),[17, 21]⟩,
  ⟨(1992,2012),[30]⟩,
  ⟨(2012,2040),[34]⟩,
  ⟨(2045,2049),[16, 24]⟩,
  ⟨(2054,2059),[40, 42, 46, 49]⟩,
  ⟨(2233,2244),[22]⟩,
  ⟨(2271,2283),[19]⟩,
  ⟨(2276,2312),[33]⟩,
  ⟨(2283,2295),[44]⟩,
  ⟨(2312,2324),[36]⟩,
  ⟨(2496,2525),[31]⟩,
  ⟨(2525,2544),[38]⟩,
  ⟨(2563,2567),[41, 43]⟩,
  ⟨(2563,2592),[14]⟩,
  ⟨(2589,2606),[8, 10]⟩,
  ⟨(2598,2616),[37]⟩,
  ⟨(2625,2631),[13, 20]⟩,
  ⟨(2801,2821),[23]⟩,
  ⟨(2821,2825),[51]⟩,
  ⟨(2850,2854),[39]⟩,
  ⟨(2873,2894),[45, 48]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1242
