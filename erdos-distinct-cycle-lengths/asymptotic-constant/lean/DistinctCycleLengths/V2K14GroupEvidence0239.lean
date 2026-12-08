module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R239
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(238, 239), (295, 296), (282, 283), (310, 300), (295, 296), (295, 296), (295, 296), (295, 296), (295, 296), (295, 296), (308, 309), (233, 234), (295, 296), (295, 296), (295, 296)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1105,1109),[6]⟩,
  ⟨(1123,1127),[12]⟩,
  ⟨(1180,1184),[0, 28]⟩,
  ⟨(1188,1195),[3]⟩,
  ⟨(1426,1431),[25]⟩,
  ⟨(1427,1433),[26]⟩,
  ⟨(1664,1670),[18]⟩,
  ⟨(1695,1701),[7]⟩,
  ⟨(1723,1728),[15]⟩,
  ⟨(1770,1776),[29]⟩,
  ⟨(1780,1785),[32]⟩,
  ⟨(1933,1940),[11]⟩,
  ⟨(1944,1948),[9, 34, 35]⟩,
  ⟨(2008,2015),[4, 5, 30]⟩,
  ⟨(2016,2023),[24, 49, 50]⟩,
  ⟨(2019,2023),[1, 2, 27]⟩,
  ⟨(2027,2031),[21, 46, 47]⟩,
  ⟨(2065,2072),[16, 17, 42]⟩,
  ⟨(2076,2080),[40]⟩,
  ⟨(2254,2262),[19]⟩,
  ⟨(2266,2269),[22]⟩,
  ⟨(2285,2293),[36]⟩,
  ⟨(2315,2318),[44]⟩,
  ⟨(2372,2375),[33]⟩,
  ⟨(2523,2532),[10, 37, 38]⟩,
  ⟨(2536,2538),[8]⟩,
  ⟨(2598,2607),[31]⟩,
  ⟨(2619,2621),[20]⟩,
  ⟨(2655,2664),[43]⟩,
  ⟨(2668,2670),[13, 14, 41]⟩,
  ⟨(2844,2854),[48]⟩,
  ⟨(2858,2859),[23, 51]⟩,
  ⟨(2889,2890),[39]⟩,
  ⟨(2907,2908),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R239
