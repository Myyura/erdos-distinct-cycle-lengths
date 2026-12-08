module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis00
public import DistinctCycleLengths.V2K14LargeBasis25
public import DistinctCycleLengths.V2K14LargeBasis26
public import DistinctCycleLengths.V2K14LargeBasis27
public import DistinctCycleLengths.V2K14LargeBasis54

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows24

open V2MaskGraph V2K14Fixed

set_option maxRecDepth 10000

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine24.part1[2], data218.complete valid218 unique218),
  (V2K14MovingAffine24.part1[3], data218.complete valid218 unique218),
  (V2K14MovingAffine24.part1[4], data104.complete valid104 unique104),
  (V2K14MovingAffine24.part1[5], data104.complete valid104 unique104),
  (V2K14MovingAffine24.part1[6], data107.complete valid107 unique107),
  (V2K14MovingAffine24.part1[7], data219.complete valid219 unique219)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine24.part2[0], data219.complete valid219 unique219),
  (V2K14MovingAffine24.part2[1], data108.complete valid108 unique108),
  (V2K14MovingAffine24.part2[2], data217.complete valid217 unique217),
  (V2K14MovingAffine24.part2[3], data219.complete valid219 unique219),
  (V2K14MovingAffine24.part2[4], data103.complete valid103 unique103),
  (V2K14MovingAffine24.part2[5], data103.complete valid103 unique103)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine24.part2[6], data104.complete valid104 unique104),
  (V2K14MovingAffine24.part2[7], data110.complete valid110 unique110),
  (V2K14MovingAffine24.part3[0], data105.complete valid105 unique105),
  (V2K14MovingAffine24.part3[1], data105.complete valid105 unique105),
  (V2K14MovingAffine24.part3[2], data109.complete valid109 unique109),
  (V2K14MovingAffine24.part3[3], data106.complete valid106 unique106)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine24.part3[4], data216.complete valid216 unique216),
  (V2K14MovingAffine24.part3[5], data102.complete valid102 unique102),
  (V2K14MovingAffine24.part3[6], data1.complete valid1 unique1),
  (V2K14MovingAffine24.part3[7], data2.complete valid2 unique2),
  (V2K14MovingAffine24.part4[1], data0.complete valid0 unique0)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok]
theorem count : bindings.length = 23 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine24.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows24
