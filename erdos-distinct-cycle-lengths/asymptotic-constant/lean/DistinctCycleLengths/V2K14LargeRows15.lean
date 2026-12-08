module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis24
public import DistinctCycleLengths.V2K14LargeBasis25
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis56
public import DistinctCycleLengths.V2K14LargeBasis58
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis80
public import DistinctCycleLengths.V2K14LargeBasis82

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows15

open V2MaskGraph V2K14Fixed

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part0[1], data233.complete valid233 unique233),
  (V2K14MovingAffine15.part0[2], data233.complete valid233 unique233),
  (V2K14MovingAffine15.part0[3], data278.complete valid278 unique278),
  (V2K14MovingAffine15.part0[4], data278.complete valid278 unique278),
  (V2K14MovingAffine15.part0[5], data278.complete valid278 unique278),
  (V2K14MovingAffine15.part0[6], data278.complete valid278 unique278)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part0[7], data277.complete valid277 unique277),
  (V2K14MovingAffine15.part1[0], data277.complete valid277 unique277),
  (V2K14MovingAffine15.part1[1], data277.complete valid277 unique277),
  (V2K14MovingAffine15.part1[2], data277.complete valid277 unique277),
  (V2K14MovingAffine15.part1[3], data277.complete valid277 unique277),
  (V2K14MovingAffine15.part1[4], data278.complete valid278 unique278)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part1[5], data28.complete valid28 unique28),
  (V2K14MovingAffine15.part1[6], data96.complete valid96 unique96),
  (V2K14MovingAffine15.part1[7], data96.complete valid96 unique96),
  (V2K14MovingAffine15.part2[0], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part2[1], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part2[2], data79.complete valid79 unique79)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part2[3], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part2[4], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part2[5], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part2[6], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part2[7], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part3[0], data79.complete valid79 unique79)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part3[1], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part3[2], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part3[3], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part3[4], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part3[5], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part3[6], data79.complete valid79 unique79)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part3[7], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part4[0], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part4[1], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part4[2], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part4[3], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part4[4], data79.complete valid79 unique79)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part4[5], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part4[6], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part4[7], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part5[0], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part5[1], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part5[2], data79.complete valid79 unique79)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part5[3], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part5[4], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part5[5], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part5[6], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part5[7], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part6[0], data79.complete valid79 unique79)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part6[1], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part6[2], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part6[3], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part6[4], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part6[5], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part6[6], data79.complete valid79 unique79)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part6[7], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part7[0], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part7[1], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part7[2], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part7[3], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part7[4], data79.complete valid79 unique79)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part7[5], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part7[6], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part7[7], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part8[0], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part8[1], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part8[2], data213.complete valid213 unique213)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part8[3], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part8[4], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part8[5], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part8[6], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part8[7], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part9[0], data79.complete valid79 unique79)]
theorem part11_ok : part11.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part9[1], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part9[2], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part9[3], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part9[4], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part9[5], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part9[6], data213.complete valid213 unique213)]
theorem part12_ok : part12.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part13 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part9[7], data79.complete valid79 unique79),
  (V2K14MovingAffine15.part10[0], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part10[1], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part10[2], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part10[3], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part10[4], data213.complete valid213 unique213)]
theorem part13_ok : part13.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part14 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part10[5], data213.complete valid213 unique213),
  (V2K14MovingAffine15.part10[6], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part10[7], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part11[0], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part11[1], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part11[2], data66.complete valid66 unique66)]
theorem part14_ok : part14.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part15 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part11[3], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part11[4], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part11[5], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part11[6], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part11[7], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part12[0], data66.complete valid66 unique66)]
theorem part15_ok : part15.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part16 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part12[1], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part12[2], data153.complete valid153 unique153),
  (V2K14MovingAffine15.part12[3], data153.complete valid153 unique153),
  (V2K14MovingAffine15.part12[4], data153.complete valid153 unique153),
  (V2K14MovingAffine15.part12[5], data328.complete valid328 unique328),
  (V2K14MovingAffine15.part12[6], data328.complete valid328 unique328)]
theorem part16_ok : part16.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part17 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part12[7], data328.complete valid328 unique328),
  (V2K14MovingAffine15.part13[0], data328.complete valid328 unique328),
  (V2K14MovingAffine15.part13[1], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part13[2], data66.complete valid66 unique66),
  (V2K14MovingAffine15.part13[3], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part13[4], data320.complete valid320 unique320)]
theorem part17_ok : part17.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part18 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part13[5], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part13[6], data4.complete valid4 unique4),
  (V2K14MovingAffine15.part13[7], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part14[0], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part14[1], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part14[2], data320.complete valid320 unique320)]
theorem part18_ok : part18.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part19 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part14[3], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part14[4], data101.complete valid101 unique101),
  (V2K14MovingAffine15.part14[5], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part14[6], data320.complete valid320 unique320),
  (V2K14MovingAffine15.part14[7], data329.complete valid329 unique329),
  (V2K14MovingAffine15.part15[0], data224.complete valid224 unique224)]
theorem part19_ok : part19.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part20 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part15[1], data224.complete valid224 unique224),
  (V2K14MovingAffine15.part15[2], data224.complete valid224 unique224),
  (V2K14MovingAffine15.part15[3], data224.complete valid224 unique224),
  (V2K14MovingAffine15.part15[4], data215.complete valid215 unique215),
  (V2K14MovingAffine15.part15[5], data215.complete valid215 unique215),
  (V2K14MovingAffine15.part15[6], data4.complete valid4 unique4)]
theorem part20_ok : part20.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part21 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine15.part15[7], data4.complete valid4 unique4)]
theorem part21_ok : part21.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok,part11_ok,part12_ok,part13_ok,part14_ok,part15_ok,part16_ok,part17_ok,part18_ok,part19_ok,part20_ok,part21_ok]
theorem count : bindings.length = 127 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine15.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows15
