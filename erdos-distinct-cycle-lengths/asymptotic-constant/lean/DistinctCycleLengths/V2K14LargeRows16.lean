module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis05
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis14
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis28
public import DistinctCycleLengths.V2K14LargeBasis31
public import DistinctCycleLengths.V2K14LargeBasis36
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14LargeBasis46
public import DistinctCycleLengths.V2K14LargeBasis48
public import DistinctCycleLengths.V2K14LargeBasis50
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis56
public import DistinctCycleLengths.V2K14LargeBasis63
public import DistinctCycleLengths.V2K14LargeBasis65
public import DistinctCycleLengths.V2K14LargeBasis68
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis71
public import DistinctCycleLengths.V2K14LargeBasis74

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows16

open V2MaskGraph V2K14Fixed

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part0[0], data4.complete valid4 unique4),
  (V2K14MovingAffine16.part0[1], data224.complete valid224 unique224),
  (V2K14MovingAffine16.part0[2], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part0[3], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part0[4], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part0[5], data58.complete valid58 unique58)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part0[6], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part0[7], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part1[0], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part1[1], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part1[2], data213.complete valid213 unique213),
  (V2K14MovingAffine16.part1[3], data79.complete valid79 unique79)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part1[4], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part1[5], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part1[6], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part1[7], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part2[0], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part2[1], data213.complete valid213 unique213)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part2[2], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part2[3], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part2[4], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part2[5], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part2[6], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part2[7], data278.complete valid278 unique278)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part3[0], data224.complete valid224 unique224),
  (V2K14MovingAffine16.part3[1], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part3[2], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part3[3], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part3[4], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part3[5], data79.complete valid79 unique79)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part3[6], data277.complete valid277 unique277),
  (V2K14MovingAffine16.part3[7], data224.complete valid224 unique224),
  (V2K14MovingAffine16.part4[0], data28.complete valid28 unique28),
  (V2K14MovingAffine16.part4[1], data4.complete valid4 unique4),
  (V2K14MovingAffine16.part4[2], data4.complete valid4 unique4),
  (V2K14MovingAffine16.part4[3], data79.complete valid79 unique79)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part4[4], data278.complete valid278 unique278),
  (V2K14MovingAffine16.part4[5], data278.complete valid278 unique278),
  (V2K14MovingAffine16.part4[6], data28.complete valid28 unique28),
  (V2K14MovingAffine16.part4[7], data66.complete valid66 unique66),
  (V2K14MovingAffine16.part5[0], data66.complete valid66 unique66),
  (V2K14MovingAffine16.part5[1], data66.complete valid66 unique66)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part5[2], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part5[3], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part5[4], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part5[5], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part5[6], data28.complete valid28 unique28),
  (V2K14MovingAffine16.part5[7], data28.complete valid28 unique28)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part6[0], data58.complete valid58 unique58),
  (V2K14MovingAffine16.part6[1], data277.complete valid277 unique277),
  (V2K14MovingAffine16.part6[2], data22.complete valid22 unique22),
  (V2K14MovingAffine16.part6[3], data22.complete valid22 unique22),
  (V2K14MovingAffine16.part6[4], data22.complete valid22 unique22),
  (V2K14MovingAffine16.part6[5], data146.complete valid146 unique146)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part6[6], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part6[7], data187.complete valid187 unique187),
  (V2K14MovingAffine16.part7[0], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part7[1], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part7[2], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part7[3], data193.complete valid193 unique193)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part7[4], data193.complete valid193 unique193),
  (V2K14MovingAffine16.part7[5], data193.complete valid193 unique193),
  (V2K14MovingAffine16.part7[6], data193.complete valid193 unique193),
  (V2K14MovingAffine16.part7[7], data193.complete valid193 unique193),
  (V2K14MovingAffine16.part8[0], data193.complete valid193 unique193),
  (V2K14MovingAffine16.part8[1], data193.complete valid193 unique193)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part8[2], data193.complete valid193 unique193),
  (V2K14MovingAffine16.part8[3], data202.complete valid202 unique202),
  (V2K14MovingAffine16.part8[4], data124.complete valid124 unique124),
  (V2K14MovingAffine16.part8[5], data22.complete valid22 unique22),
  (V2K14MovingAffine16.part8[6], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part8[7], data146.complete valid146 unique146)]
theorem part11_ok : part11.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part9[0], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part9[1], data286.complete valid286 unique286),
  (V2K14MovingAffine16.part9[2], data286.complete valid286 unique286),
  (V2K14MovingAffine16.part9[3], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part9[4], data260.complete valid260 unique260),
  (V2K14MovingAffine16.part9[5], data274.complete valid274 unique274)]
theorem part12_ok : part12.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part13 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part9[6], data277.complete valid277 unique277),
  (V2K14MovingAffine16.part9[7], data277.complete valid277 unique277),
  (V2K14MovingAffine16.part10[0], data277.complete valid277 unique277),
  (V2K14MovingAffine16.part10[1], data253.complete valid253 unique253),
  (V2K14MovingAffine16.part10[2], data296.complete valid296 unique296),
  (V2K14MovingAffine16.part10[3], data58.complete valid58 unique58)]
theorem part13_ok : part13.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part14 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part10[4], data79.complete valid79 unique79),
  (V2K14MovingAffine16.part10[5], data114.complete valid114 unique114),
  (V2K14MovingAffine16.part10[6], data114.complete valid114 unique114),
  (V2K14MovingAffine16.part13[2], data66.complete valid66 unique66),
  (V2K14MovingAffine16.part13[7], data146.complete valid146 unique146),
  (V2K14MovingAffine16.part14[0], data146.complete valid146 unique146)]
theorem part14_ok : part14.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part15 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine16.part14[2], data66.complete valid66 unique66),
  (V2K14MovingAffine16.part14[3], data66.complete valid66 unique66),
  (V2K14MovingAffine16.part14[4], data66.complete valid66 unique66),
  (V2K14MovingAffine16.part14[6], data153.complete valid153 unique153),
  (V2K14MovingAffine16.part15[6], data114.complete valid114 unique114)]
theorem part15_ok : part15.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok,part11_ok,part12_ok,part13_ok,part14_ok,part15_ok]
theorem count : bindings.length = 95 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine16.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows16
