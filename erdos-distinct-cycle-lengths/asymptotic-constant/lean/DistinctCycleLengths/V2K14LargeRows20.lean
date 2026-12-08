module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis00
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis02
public import DistinctCycleLengths.V2K14LargeBasis03
public import DistinctCycleLengths.V2K14LargeBasis04
public import DistinctCycleLengths.V2K14LargeBasis05
public import DistinctCycleLengths.V2K14LargeBasis06
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis08
public import DistinctCycleLengths.V2K14LargeBasis10
public import DistinctCycleLengths.V2K14LargeBasis12
public import DistinctCycleLengths.V2K14LargeBasis13
public import DistinctCycleLengths.V2K14LargeBasis15
public import DistinctCycleLengths.V2K14LargeBasis17
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis20
public import DistinctCycleLengths.V2K14LargeBasis21
public import DistinctCycleLengths.V2K14LargeBasis24
public import DistinctCycleLengths.V2K14LargeBasis27
public import DistinctCycleLengths.V2K14LargeBasis29
public import DistinctCycleLengths.V2K14LargeBasis30
public import DistinctCycleLengths.V2K14LargeBasis31
public import DistinctCycleLengths.V2K14LargeBasis32
public import DistinctCycleLengths.V2K14LargeBasis34
public import DistinctCycleLengths.V2K14LargeBasis39
public import DistinctCycleLengths.V2K14LargeBasis44
public import DistinctCycleLengths.V2K14LargeBasis45
public import DistinctCycleLengths.V2K14LargeBasis46
public import DistinctCycleLengths.V2K14LargeBasis52
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis59
public import DistinctCycleLengths.V2K14LargeBasis62
public import DistinctCycleLengths.V2K14LargeBasis63
public import DistinctCycleLengths.V2K14LargeBasis64
public import DistinctCycleLengths.V2K14LargeBasis67
public import DistinctCycleLengths.V2K14LargeBasis68
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis71
public import DistinctCycleLengths.V2K14LargeBasis72
public import DistinctCycleLengths.V2K14LargeBasis76
public import DistinctCycleLengths.V2K14LargeBasis77
public import DistinctCycleLengths.V2K14LargeBasis79
public import DistinctCycleLengths.V2K14LargeBasis83
public import DistinctCycleLengths.V2K14LargeBasis84
public import DistinctCycleLengths.V2K14LargeBasis85
public import DistinctCycleLengths.V2K14LargeBasis86
public import DistinctCycleLengths.V2K14LargeBasis88
public import DistinctCycleLengths.V2K14LargeBasis89
public import DistinctCycleLengths.V2K14LargeBasis90
public import DistinctCycleLengths.V2K14LargeBasis92
public import DistinctCycleLengths.V2K14LargeBasis93
public import DistinctCycleLengths.V2K14LargeBasis94
public import DistinctCycleLengths.V2K14LargeBasis95
public import DistinctCycleLengths.V2K14LargeBasis96

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows20

open V2MaskGraph V2K14Fixed

set_option maxRecDepth 10000

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part0[3], data23.complete valid23 unique23),
  (V2K14MovingAffine20.part0[6], data60.complete valid60 unique60),
  (V2K14MovingAffine20.part1[1], data99.complete valid99 unique99),
  (V2K14MovingAffine20.part1[2], data99.complete valid99 unique99),
  (V2K14MovingAffine20.part1[3], data183.complete valid183 unique183),
  (V2K14MovingAffine20.part1[4], data289.complete valid289 unique289)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part1[5], data179.complete valid179 unique179),
  (V2K14MovingAffine20.part1[6], data291.complete valid291 unique291),
  (V2K14MovingAffine20.part1[7], data179.complete valid179 unique179),
  (V2K14MovingAffine20.part2[0], data179.complete valid179 unique179),
  (V2K14MovingAffine20.part2[1], data273.complete valid273 unique273),
  (V2K14MovingAffine20.part2[2], data69.complete valid69 unique69)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part2[3], data290.complete valid290 unique290),
  (V2K14MovingAffine20.part2[4], data130.complete valid130 unique130),
  (V2K14MovingAffine20.part2[5], data279.complete valid279 unique279),
  (V2K14MovingAffine20.part2[6], data289.complete valid289 unique289),
  (V2K14MovingAffine20.part2[7], data289.complete valid289 unique289),
  (V2K14MovingAffine20.part3[0], data289.complete valid289 unique289)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part3[1], data259.complete valid259 unique259),
  (V2K14MovingAffine20.part3[4], data49.complete valid49 unique49),
  (V2K14MovingAffine20.part3[5], data49.complete valid49 unique49),
  (V2K14MovingAffine20.part3[6], data272.complete valid272 unique272),
  (V2K14MovingAffine20.part3[7], data84.complete valid84 unique84),
  (V2K14MovingAffine20.part4[0], data318.complete valid318 unique318)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part4[1], data119.complete valid119 unique119),
  (V2K14MovingAffine20.part4[2], data83.complete valid83 unique83),
  (V2K14MovingAffine20.part4[3], data269.complete valid269 unique269),
  (V2K14MovingAffine20.part4[4], data290.complete valid290 unique290),
  (V2K14MovingAffine20.part4[5], data35.complete valid35 unique35),
  (V2K14MovingAffine20.part4[6], data318.complete valid318 unique318)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part4[7], data290.complete valid290 unique290),
  (V2K14MovingAffine20.part5[0], data79.complete valid79 unique79),
  (V2K14MovingAffine20.part5[1], data214.complete valid214 unique214),
  (V2K14MovingAffine20.part5[2], data83.complete valid83 unique83),
  (V2K14MovingAffine20.part5[3], data83.complete valid83 unique83),
  (V2K14MovingAffine20.part5[4], data318.complete valid318 unique318)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part5[5], data80.complete valid80 unique80),
  (V2K14MovingAffine20.part5[6], data185.complete valid185 unique185),
  (V2K14MovingAffine20.part5[7], data311.complete valid311 unique311),
  (V2K14MovingAffine20.part6[6], data309.complete valid309 unique309),
  (V2K14MovingAffine20.part6[7], data345.complete valid345 unique345),
  (V2K14MovingAffine20.part7[0], data287.complete valid287 unique287)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part7[1], data336.complete valid336 unique336),
  (V2K14MovingAffine20.part7[2], data308.complete valid308 unique308),
  (V2K14MovingAffine20.part7[3], data341.complete valid341 unique341),
  (V2K14MovingAffine20.part7[4], data342.complete valid342 unique342),
  (V2K14MovingAffine20.part7[5], data307.complete valid307 unique307),
  (V2K14MovingAffine20.part7[6], data307.complete valid307 unique307)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part7[7], data51.complete valid51 unique51),
  (V2K14MovingAffine20.part8[0], data343.complete valid343 unique343),
  (V2K14MovingAffine20.part8[1], data252.complete valid252 unique252),
  (V2K14MovingAffine20.part8[2], data237.complete valid237 unique237),
  (V2K14MovingAffine20.part8[3], data332.complete valid332 unique332),
  (V2K14MovingAffine20.part8[5], data17.complete valid17 unique17)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part8[6], data27.complete valid27 unique27),
  (V2K14MovingAffine20.part8[7], data31.complete valid31 unique31),
  (V2K14MovingAffine20.part9[0], data42.complete valid42 unique42),
  (V2K14MovingAffine20.part9[1], data159.complete valid159 unique159),
  (V2K14MovingAffine20.part9[2], data333.complete valid333 unique333),
  (V2K14MovingAffine20.part9[3], data20.complete valid20 unique20)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part9[4], data212.complete valid212 unique212),
  (V2K14MovingAffine20.part9[6], data249.complete valid249 unique249),
  (V2K14MovingAffine20.part9[7], data239.complete valid239 unique239),
  (V2K14MovingAffine20.part10[3], data18.complete valid18 unique18),
  (V2K14MovingAffine20.part10[4], data14.complete valid14 unique14),
  (V2K14MovingAffine20.part10[5], data255.complete valid255 unique255)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part10[6], data9.complete valid9 unique9),
  (V2K14MovingAffine20.part10[7], data9.complete valid9 unique9),
  (V2K14MovingAffine20.part11[0], data290.complete valid290 unique290),
  (V2K14MovingAffine20.part11[1], data290.complete valid290 unique290),
  (V2K14MovingAffine20.part11[2], data5.complete valid5 unique5),
  (V2K14MovingAffine20.part11[3], data3.complete valid3 unique3)]
theorem part11_ok : part11.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part11[4], data305.complete valid305 unique305),
  (V2K14MovingAffine20.part11[5], data126.complete valid126 unique126),
  (V2K14MovingAffine20.part11[6], data210.complete valid210 unique210),
  (V2K14MovingAffine20.part11[7], data210.complete valid210 unique210),
  (V2K14MovingAffine20.part12[0], data123.complete valid123 unique123),
  (V2K14MovingAffine20.part12[1], data111.complete valid111 unique111)]
theorem part12_ok : part12.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part13 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part12[2], data139.complete valid139 unique139),
  (V2K14MovingAffine20.part12[3], data117.complete valid117 unique117),
  (V2K14MovingAffine20.part12[4], data177.complete valid177 unique177),
  (V2K14MovingAffine20.part12[5], data53.complete valid53 unique53),
  (V2K14MovingAffine20.part12[6], data53.complete valid53 unique53),
  (V2K14MovingAffine20.part12[7], data53.complete valid53 unique53)]
theorem part13_ok : part13.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part14 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part13[0], data55.complete valid55 unique55),
  (V2K14MovingAffine20.part13[4], data23.complete valid23 unique23),
  (V2K14MovingAffine20.part13[5], data70.complete valid70 unique70),
  (V2K14MovingAffine20.part13[6], data346.complete valid346 unique346),
  (V2K14MovingAffine20.part13[7], data374.complete valid374 unique374),
  (V2K14MovingAffine20.part14[0], data375.complete valid375 unique375)]
theorem part14_ok : part14.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part15 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part14[1], data371.complete valid371 unique371),
  (V2K14MovingAffine20.part14[2], data384.complete valid384 unique384),
  (V2K14MovingAffine20.part14[3], data369.complete valid369 unique369),
  (V2K14MovingAffine20.part14[4], data378.complete valid378 unique378),
  (V2K14MovingAffine20.part14[5], data383.complete valid383 unique383),
  (V2K14MovingAffine20.part14[6], data370.complete valid370 unique370)]
theorem part15_ok : part15.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part16 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part14[7], data387.complete valid387 unique387),
  (V2K14MovingAffine20.part15[0], data376.complete valid376 unique376),
  (V2K14MovingAffine20.part15[1], data355.complete valid355 unique355),
  (V2K14MovingAffine20.part15[2], data360.complete valid360 unique360),
  (V2K14MovingAffine20.part15[3], data361.complete valid361 unique361),
  (V2K14MovingAffine20.part15[4], data354.complete valid354 unique354)]
theorem part16_ok : part16.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part17 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine20.part15[5], data356.complete valid356 unique356),
  (V2K14MovingAffine20.part15[6], data363.complete valid363 unique363),
  (V2K14MovingAffine20.part15[7], data362.complete valid362 unique362)]
theorem part17_ok : part17.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok,part11_ok,part12_ok,part13_ok,part14_ok,part15_ok,part16_ok,part17_ok]
theorem count : bindings.length = 105 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine20.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows20
