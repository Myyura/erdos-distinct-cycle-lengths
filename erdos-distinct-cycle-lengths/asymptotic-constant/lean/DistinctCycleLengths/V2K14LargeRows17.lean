module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis08
public import DistinctCycleLengths.V2K14LargeBasis09
public import DistinctCycleLengths.V2K14LargeBasis14
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis17
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis24
public import DistinctCycleLengths.V2K14LargeBasis25
public import DistinctCycleLengths.V2K14LargeBasis29
public import DistinctCycleLengths.V2K14LargeBasis36
public import DistinctCycleLengths.V2K14LargeBasis37
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14LargeBasis40
public import DistinctCycleLengths.V2K14LargeBasis41
public import DistinctCycleLengths.V2K14LargeBasis44
public import DistinctCycleLengths.V2K14LargeBasis45
public import DistinctCycleLengths.V2K14LargeBasis48
public import DistinctCycleLengths.V2K14LargeBasis62
public import DistinctCycleLengths.V2K14LargeBasis68
public import DistinctCycleLengths.V2K14LargeBasis77
public import DistinctCycleLengths.V2K14LargeBasis79
public import DistinctCycleLengths.V2K14LargeBasis80
public import DistinctCycleLengths.V2K14LargeBasis82

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows17

open V2MaskGraph V2K14Fixed

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part0[7], data28.complete valid28 unique28),
  (V2K14MovingAffine17.part1[0], data28.complete valid28 unique28),
  (V2K14MovingAffine17.part2[3], data79.complete valid79 unique79),
  (V2K14MovingAffine17.part2[4], data79.complete valid79 unique79),
  (V2K14MovingAffine17.part2[5], data146.complete valid146 unique146),
  (V2K14MovingAffine17.part2[6], data193.complete valid193 unique193)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part2[7], data193.complete valid193 unique193),
  (V2K14MovingAffine17.part3[2], data153.complete valid153 unique153),
  (V2K14MovingAffine17.part3[4], data66.complete valid66 unique66),
  (V2K14MovingAffine17.part4[1], data58.complete valid58 unique58),
  (V2K14MovingAffine17.part4[4], data193.complete valid193 unique193),
  (V2K14MovingAffine17.part4[5], data146.complete valid146 unique146)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part4[6], data146.complete valid146 unique146),
  (V2K14MovingAffine17.part5[0], data4.complete valid4 unique4),
  (V2K14MovingAffine17.part5[5], data28.complete valid28 unique28),
  (V2K14MovingAffine17.part5[6], data28.complete valid28 unique28),
  (V2K14MovingAffine17.part5[7], data58.complete valid58 unique58),
  (V2K14MovingAffine17.part6[0], data101.complete valid101 unique101)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part6[1], data4.complete valid4 unique4),
  (V2K14MovingAffine17.part7[1], data96.complete valid96 unique96),
  (V2K14MovingAffine17.part7[4], data165.complete valid165 unique165),
  (V2K14MovingAffine17.part8[2], data251.complete valid251 unique251),
  (V2K14MovingAffine17.part8[4], data328.complete valid328 unique328),
  (V2K14MovingAffine17.part8[5], data328.complete valid328 unique328)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part8[6], data328.complete valid328 unique328),
  (V2K14MovingAffine17.part8[7], data32.complete valid32 unique32),
  (V2K14MovingAffine17.part9[1], data320.complete valid320 unique320),
  (V2K14MovingAffine17.part9[5], data328.complete valid328 unique328),
  (V2K14MovingAffine17.part9[6], data79.complete valid79 unique79),
  (V2K14MovingAffine17.part9[7], data79.complete valid79 unique79)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part10[0], data79.complete valid79 unique79),
  (V2K14MovingAffine17.part11[0], data274.complete valid274 unique274),
  (V2K14MovingAffine17.part11[3], data4.complete valid4 unique4),
  (V2K14MovingAffine17.part11[4], data58.complete valid58 unique58),
  (V2K14MovingAffine17.part11[6], data320.complete valid320 unique320),
  (V2K14MovingAffine17.part12[2], data193.complete valid193 unique193)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part12[3], data66.complete valid66 unique66),
  (V2K14MovingAffine17.part12[4], data66.complete valid66 unique66),
  (V2K14MovingAffine17.part12[5], data162.complete valid162 unique162),
  (V2K14MovingAffine17.part12[6], data150.complete valid150 unique150),
  (V2K14MovingAffine17.part12[7], data179.complete valid179 unique179),
  (V2K14MovingAffine17.part13[0], data179.complete valid179 unique179)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part13[1], data179.complete valid179 unique179),
  (V2K14MovingAffine17.part13[2], data179.complete valid179 unique179),
  (V2K14MovingAffine17.part13[3], data179.complete valid179 unique179),
  (V2K14MovingAffine17.part13[4], data145.complete valid145 unique145),
  (V2K14MovingAffine17.part13[5], data179.complete valid179 unique179),
  (V2K14MovingAffine17.part13[6], data179.complete valid179 unique179)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part13[7], data118.complete valid118 unique118),
  (V2K14MovingAffine17.part14[0], data176.complete valid176 unique176),
  (V2K14MovingAffine17.part14[1], data178.complete valid178 unique178),
  (V2K14MovingAffine17.part14[2], data180.complete valid180 unique180),
  (V2K14MovingAffine17.part14[3], data179.complete valid179 unique179),
  (V2K14MovingAffine17.part14[5], data56.complete valid56 unique56)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part14[6], data318.complete valid318 unique318),
  (V2K14MovingAffine17.part15[0], data38.complete valid38 unique38),
  (V2K14MovingAffine17.part15[3], data69.complete valid69 unique69),
  (V2K14MovingAffine17.part15[4], data67.complete valid67 unique67),
  (V2K14MovingAffine17.part15[5], data56.complete valid56 unique56),
  (V2K14MovingAffine17.part15[6], data310.complete valid310 unique310)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine17.part15[7], data273.complete valid273 unique273)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok]
theorem count : bindings.length = 61 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine17.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows17
