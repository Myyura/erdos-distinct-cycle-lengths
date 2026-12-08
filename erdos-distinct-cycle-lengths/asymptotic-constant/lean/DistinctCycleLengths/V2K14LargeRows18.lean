module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis02
public import DistinctCycleLengths.V2K14LargeBasis03
public import DistinctCycleLengths.V2K14LargeBasis04
public import DistinctCycleLengths.V2K14LargeBasis06
public import DistinctCycleLengths.V2K14LargeBasis08
public import DistinctCycleLengths.V2K14LargeBasis09
public import DistinctCycleLengths.V2K14LargeBasis10
public import DistinctCycleLengths.V2K14LargeBasis11
public import DistinctCycleLengths.V2K14LargeBasis12
public import DistinctCycleLengths.V2K14LargeBasis14
public import DistinctCycleLengths.V2K14LargeBasis18
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis21
public import DistinctCycleLengths.V2K14LargeBasis22
public import DistinctCycleLengths.V2K14LargeBasis24
public import DistinctCycleLengths.V2K14LargeBasis30
public import DistinctCycleLengths.V2K14LargeBasis31
public import DistinctCycleLengths.V2K14LargeBasis32
public import DistinctCycleLengths.V2K14LargeBasis34
public import DistinctCycleLengths.V2K14LargeBasis35
public import DistinctCycleLengths.V2K14LargeBasis36
public import DistinctCycleLengths.V2K14LargeBasis37
public import DistinctCycleLengths.V2K14LargeBasis38
public import DistinctCycleLengths.V2K14LargeBasis40
public import DistinctCycleLengths.V2K14LargeBasis41
public import DistinctCycleLengths.V2K14LargeBasis47
public import DistinctCycleLengths.V2K14LargeBasis49
public import DistinctCycleLengths.V2K14LargeBasis50
public import DistinctCycleLengths.V2K14LargeBasis51
public import DistinctCycleLengths.V2K14LargeBasis52
public import DistinctCycleLengths.V2K14LargeBasis55
public import DistinctCycleLengths.V2K14LargeBasis56
public import DistinctCycleLengths.V2K14LargeBasis57
public import DistinctCycleLengths.V2K14LargeBasis58
public import DistinctCycleLengths.V2K14LargeBasis60
public import DistinctCycleLengths.V2K14LargeBasis61
public import DistinctCycleLengths.V2K14LargeBasis64
public import DistinctCycleLengths.V2K14LargeBasis65
public import DistinctCycleLengths.V2K14LargeBasis66
public import DistinctCycleLengths.V2K14LargeBasis68
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis70
public import DistinctCycleLengths.V2K14LargeBasis72
public import DistinctCycleLengths.V2K14LargeBasis73
public import DistinctCycleLengths.V2K14LargeBasis75
public import DistinctCycleLengths.V2K14LargeBasis77
public import DistinctCycleLengths.V2K14LargeBasis79
public import DistinctCycleLengths.V2K14LargeBasis80
public import DistinctCycleLengths.V2K14LargeBasis81
public import DistinctCycleLengths.V2K14LargeBasis82
public import DistinctCycleLengths.V2K14LargeBasis84
public import DistinctCycleLengths.V2K14LargeBasis85

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows18

open V2MaskGraph V2K14Fixed

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part0[0], data258.complete valid258 unique258),
  (V2K14MovingAffine18.part0[1], data24.complete valid24 unique24),
  (V2K14MovingAffine18.part0[2], data24.complete valid24 unique24),
  (V2K14MovingAffine18.part0[3], data25.complete valid25 unique25),
  (V2K14MovingAffine18.part0[6], data121.complete valid121 unique121),
  (V2K14MovingAffine18.part0[7], data144.complete valid144 unique144)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part1[0], data201.complete valid201 unique201),
  (V2K14MovingAffine18.part1[3], data321.complete valid321 unique321),
  (V2K14MovingAffine18.part1[5], data291.complete valid291 unique291),
  (V2K14MovingAffine18.part1[6], data125.complete valid125 unique125),
  (V2K14MovingAffine18.part1[7], data47.complete valid47 unique47),
  (V2K14MovingAffine18.part2[1], data49.complete valid49 unique49)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part2[2], data38.complete valid38 unique38),
  (V2K14MovingAffine18.part2[4], data262.complete valid262 unique262),
  (V2K14MovingAffine18.part2[5], data36.complete valid36 unique36),
  (V2K14MovingAffine18.part2[6], data7.complete valid7 unique7),
  (V2K14MovingAffine18.part2[7], data326.complete valid326 unique326),
  (V2K14MovingAffine18.part3[0], data301.complete valid301 unique301)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part3[1], data149.complete valid149 unique149),
  (V2K14MovingAffine18.part3[3], data276.complete valid276 unique276),
  (V2K14MovingAffine18.part3[6], data209.complete valid209 unique209),
  (V2K14MovingAffine18.part3[7], data99.complete valid99 unique99),
  (V2K14MovingAffine18.part4[0], data292.complete valid292 unique292),
  (V2K14MovingAffine18.part4[2], data43.complete valid43 unique43)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part4[3], data290.complete valid290 unique290),
  (V2K14MovingAffine18.part4[5], data203.complete valid203 unique203),
  (V2K14MovingAffine18.part4[6], data10.complete valid10 unique10),
  (V2K14MovingAffine18.part4[7], data229.complete valid229 unique229),
  (V2K14MovingAffine18.part5[0], data122.complete valid122 unique122),
  (V2K14MovingAffine18.part5[1], data121.complete valid121 unique121)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part5[2], data275.complete valid275 unique275),
  (V2K14MovingAffine18.part5[5], data90.complete valid90 unique90),
  (V2K14MovingAffine18.part5[6], data74.complete valid74 unique74),
  (V2K14MovingAffine18.part6[1], data6.complete valid6 unique6),
  (V2K14MovingAffine18.part6[2], data26.complete valid26 unique26),
  (V2K14MovingAffine18.part6[6], data90.complete valid90 unique90)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part7[0], data148.complete valid148 unique148),
  (V2K14MovingAffine18.part7[4], data33.complete valid33 unique33),
  (V2K14MovingAffine18.part7[5], data205.complete valid205 unique205),
  (V2K14MovingAffine18.part7[6], data77.complete valid77 unique77),
  (V2K14MovingAffine18.part8[1], data275.complete valid275 unique275),
  (V2K14MovingAffine18.part8[3], data318.complete valid318 unique318)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part8[4], data161.complete valid161 unique161),
  (V2K14MovingAffine18.part8[5], data152.complete valid152 unique152),
  (V2K14MovingAffine18.part8[6], data138.complete valid138 unique138),
  (V2K14MovingAffine18.part8[7], data140.complete valid140 unique140),
  (V2K14MovingAffine18.part9[0], data84.complete valid84 unique84),
  (V2K14MovingAffine18.part9[1], data289.complete valid289 unique289)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part9[2], data227.complete valid227 unique227),
  (V2K14MovingAffine18.part9[3], data16.complete valid16 unique16),
  (V2K14MovingAffine18.part9[4], data265.complete valid265 unique265),
  (V2K14MovingAffine18.part9[5], data310.complete valid310 unique310),
  (V2K14MovingAffine18.part9[6], data99.complete valid99 unique99),
  (V2K14MovingAffine18.part9[7], data295.complete valid295 unique295)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part10[0], data340.complete valid340 unique340),
  (V2K14MovingAffine18.part10[2], data330.complete valid330 unique330),
  (V2K14MovingAffine18.part10[4], data261.complete valid261 unique261),
  (V2K14MovingAffine18.part10[5], data88.complete valid88 unique88),
  (V2K14MovingAffine18.part10[7], data166.complete valid166 unique166),
  (V2K14MovingAffine18.part11[0], data302.complete valid302 unique302)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part11[1], data234.complete valid234 unique234),
  (V2K14MovingAffine18.part11[3], data266.complete valid266 unique266),
  (V2K14MovingAffine18.part11[4], data37.complete valid37 unique37),
  (V2K14MovingAffine18.part11[6], data225.complete valid225 unique225),
  (V2K14MovingAffine18.part12[3], data40.complete valid40 unique40),
  (V2K14MovingAffine18.part12[4], data196.complete valid196 unique196)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part12[6], data257.complete valid257 unique257),
  (V2K14MovingAffine18.part12[7], data57.complete valid57 unique57),
  (V2K14MovingAffine18.part13[0], data283.complete valid283 unique283),
  (V2K14MovingAffine18.part13[1], data230.complete valid230 unique230),
  (V2K14MovingAffine18.part13[3], data242.complete valid242 unique242),
  (V2K14MovingAffine18.part13[4], data99.complete valid99 unique99)]
theorem part11_ok : part11.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part13[6], data326.complete valid326 unique326),
  (V2K14MovingAffine18.part14[0], data26.complete valid26 unique26),
  (V2K14MovingAffine18.part14[1], data46.complete valid46 unique46),
  (V2K14MovingAffine18.part14[2], data12.complete valid12 unique12),
  (V2K14MovingAffine18.part14[3], data49.complete valid49 unique49),
  (V2K14MovingAffine18.part14[4], data338.complete valid338 unique338)]
theorem part12_ok : part12.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part13 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine18.part14[5], data199.complete valid199 unique199),
  (V2K14MovingAffine18.part14[6], data246.complete valid246 unique246),
  (V2K14MovingAffine18.part15[1], data240.complete valid240 unique240),
  (V2K14MovingAffine18.part15[5], data220.complete valid220 unique220),
  (V2K14MovingAffine18.part15[6], data189.complete valid189 unique189),
  (V2K14MovingAffine18.part15[7], data129.complete valid129 unique129)]
theorem part13_ok : part13.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok,part11_ok,part12_ok,part13_ok]
theorem count : bindings.length = 84 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine18.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows18
