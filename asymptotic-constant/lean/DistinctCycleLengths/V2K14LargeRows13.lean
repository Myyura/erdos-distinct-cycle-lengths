module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis05
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis31
public import DistinctCycleLengths.V2K14LargeBasis48
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis58
public import DistinctCycleLengths.V2K14LargeBasis59
public import DistinctCycleLengths.V2K14LargeBasis61
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis70
public import DistinctCycleLengths.V2K14LargeBasis74
public import DistinctCycleLengths.V2K14LargeBasis80
public import DistinctCycleLengths.V2K14LargeBasis82

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows13

open V2MaskGraph V2K14Fixed

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part1[4], data233.complete valid233 unique233),
  (V2K14MovingAffine13.part1[5], data233.complete valid233 unique233),
  (V2K14MovingAffine13.part1[6], data233.complete valid233 unique233),
  (V2K14MovingAffine13.part2[3], data277.complete valid277 unique277),
  (V2K14MovingAffine13.part2[4], data277.complete valid277 unique277),
  (V2K14MovingAffine13.part2[5], data278.complete valid278 unique278)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part2[6], data278.complete valid278 unique278),
  (V2K14MovingAffine13.part2[7], data278.complete valid278 unique278),
  (V2K14MovingAffine13.part3[0], data277.complete valid277 unique277),
  (V2K14MovingAffine13.part3[2], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part3[3], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part3[4], data28.complete valid28 unique28)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part3[5], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part3[6], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part3[7], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part4[6], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part5[1], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part5[2], data28.complete valid28 unique28)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part5[7], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part6[0], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part6[1], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part6[2], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part6[3], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part6[4], data79.complete valid79 unique79)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part6[5], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part6[6], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part6[7], data213.complete valid213 unique213),
  (V2K14MovingAffine13.part7[0], data213.complete valid213 unique213),
  (V2K14MovingAffine13.part7[1], data66.complete valid66 unique66),
  (V2K14MovingAffine13.part7[2], data328.complete valid328 unique328)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part7[3], data328.complete valid328 unique328),
  (V2K14MovingAffine13.part7[4], data320.complete valid320 unique320),
  (V2K14MovingAffine13.part7[5], data4.complete valid4 unique4),
  (V2K14MovingAffine13.part8[1], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part8[2], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part8[3], data79.complete valid79 unique79)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part8[4], data277.complete valid277 unique277),
  (V2K14MovingAffine13.part8[6], data79.complete valid79 unique79),
  (V2K14MovingAffine13.part8[7], data278.complete valid278 unique278),
  (V2K14MovingAffine13.part9[0], data277.complete valid277 unique277),
  (V2K14MovingAffine13.part9[1], data28.complete valid28 unique28),
  (V2K14MovingAffine13.part9[2], data277.complete valid277 unique277)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part9[4], data22.complete valid22 unique22),
  (V2K14MovingAffine13.part9[5], data124.complete valid124 unique124),
  (V2K14MovingAffine13.part9[6], data244.complete valid244 unique244),
  (V2K14MovingAffine13.part9[7], data195.complete valid195 unique195),
  (V2K14MovingAffine13.part10[3], data297.complete valid297 unique297),
  (V2K14MovingAffine13.part10[4], data238.complete valid238 unique238)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine13.part11[0], data282.complete valid282 unique282),
  (V2K14MovingAffine13.part11[1], data277.complete valid277 unique277),
  (V2K14MovingAffine13.part11[2], data277.complete valid277 unique277)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok]
theorem count : bindings.length = 51 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine13.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows13
