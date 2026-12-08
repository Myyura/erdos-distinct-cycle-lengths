module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis01
public import DistinctCycleLengths.V2K14LargeBasis05
public import DistinctCycleLengths.V2K14LargeBasis09
public import DistinctCycleLengths.V2K14LargeBasis10
public import DistinctCycleLengths.V2K14LargeBasis11
public import DistinctCycleLengths.V2K14LargeBasis12
public import DistinctCycleLengths.V2K14LargeBasis13
public import DistinctCycleLengths.V2K14LargeBasis15
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis17
public import DistinctCycleLengths.V2K14LargeBasis18
public import DistinctCycleLengths.V2K14LargeBasis19
public import DistinctCycleLengths.V2K14LargeBasis20
public import DistinctCycleLengths.V2K14LargeBasis21
public import DistinctCycleLengths.V2K14LargeBasis22
public import DistinctCycleLengths.V2K14LargeBasis23
public import DistinctCycleLengths.V2K14LargeBasis24
public import DistinctCycleLengths.V2K14LargeBasis25
public import DistinctCycleLengths.V2K14LargeBasis32
public import DistinctCycleLengths.V2K14LargeBasis40
public import DistinctCycleLengths.V2K14LargeBasis41
public import DistinctCycleLengths.V2K14LargeBasis42
public import DistinctCycleLengths.V2K14LargeBasis43
public import DistinctCycleLengths.V2K14LargeBasis45
public import DistinctCycleLengths.V2K14LargeBasis46
public import DistinctCycleLengths.V2K14LargeBasis47
public import DistinctCycleLengths.V2K14LargeBasis48
public import DistinctCycleLengths.V2K14LargeBasis49
public import DistinctCycleLengths.V2K14LargeBasis52
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis56
public import DistinctCycleLengths.V2K14LargeBasis65
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis71
public import DistinctCycleLengths.V2K14LargeBasis74
public import DistinctCycleLengths.V2K14LargeBasis75
public import DistinctCycleLengths.V2K14LargeBasis78
public import DistinctCycleLengths.V2K14LargeBasis80
public import DistinctCycleLengths.V2K14LargeBasis81
public import DistinctCycleLengths.V2K14LargeBasis83
public import DistinctCycleLengths.V2K14LargeBasis86
public import DistinctCycleLengths.V2K14LargeBasis87
public import DistinctCycleLengths.V2K14LargeBasis88
public import DistinctCycleLengths.V2K14LargeBasis89
public import DistinctCycleLengths.V2K14LargeBasis91
public import DistinctCycleLengths.V2K14LargeBasis92
public import DistinctCycleLengths.V2K14LargeBasis93
public import DistinctCycleLengths.V2K14LargeBasis94
public import DistinctCycleLengths.V2K14LargeBasis95
public import DistinctCycleLengths.V2K14LargeBasis96

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows21

open V2MaskGraph V2K14Fixed

set_option maxRecDepth 10000

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part0[0], data366.complete valid366 unique366),
  (V2K14MovingAffine21.part0[1], data94.complete valid94 unique94),
  (V2K14MovingAffine21.part0[2], data93.complete valid93 unique93),
  (V2K14MovingAffine21.part0[3], data380.complete valid380 unique380),
  (V2K14MovingAffine21.part0[5], data335.complete valid335 unique335),
  (V2K14MovingAffine21.part0[6], data211.complete valid211 unique211)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part1[0], data263.complete valid263 unique263),
  (V2K14MovingAffine21.part1[1], data365.complete valid365 unique365),
  (V2K14MovingAffine21.part1[3], data98.complete valid98 unique98),
  (V2K14MovingAffine21.part1[4], data322.complete valid322 unique322),
  (V2K14MovingAffine21.part1[5], data285.complete valid285 unique285),
  (V2K14MovingAffine21.part1[6], data72.complete valid72 unique72)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part1[7], data99.complete valid99 unique99),
  (V2K14MovingAffine21.part2[0], data45.complete valid45 unique45),
  (V2K14MovingAffine21.part2[1], data298.complete valid298 unique298),
  (V2K14MovingAffine21.part2[4], data89.complete valid89 unique89),
  (V2K14MovingAffine21.part2[5], data21.complete valid21 unique21),
  (V2K14MovingAffine21.part2[6], data163.complete valid163 unique163)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part3[1], data303.complete valid303 unique303),
  (V2K14MovingAffine21.part3[2], data78.complete valid78 unique78),
  (V2K14MovingAffine21.part3[3], data173.complete valid173 unique173),
  (V2K14MovingAffine21.part3[7], data71.complete valid71 unique71),
  (V2K14MovingAffine21.part4[2], data62.complete valid62 unique62),
  (V2K14MovingAffine21.part4[3], data327.complete valid327 unique327)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part4[5], data82.complete valid82 unique82),
  (V2K14MovingAffine21.part4[7], data169.complete valid169 unique169),
  (V2K14MovingAffine21.part5[1], data168.complete valid168 unique168),
  (V2K14MovingAffine21.part5[4], data175.complete valid175 unique175),
  (V2K14MovingAffine21.part5[6], data197.complete valid197 unique197),
  (V2K14MovingAffine21.part5[7], data76.complete valid76 unique76)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part6[0], data300.complete valid300 unique300),
  (V2K14MovingAffine21.part6[2], data48.complete valid48 unique48),
  (V2K14MovingAffine21.part6[3], data182.complete valid182 unique182),
  (V2K14MovingAffine21.part6[5], data54.complete valid54 unique54),
  (V2K14MovingAffine21.part6[6], data65.complete valid65 unique65),
  (V2K14MovingAffine21.part6[7], data100.complete valid100 unique100)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part7[0], data164.complete valid164 unique164),
  (V2K14MovingAffine21.part7[1], data41.complete valid41 unique41),
  (V2K14MovingAffine21.part7[2], data75.complete valid75 unique75),
  (V2K14MovingAffine21.part7[4], data192.complete valid192 unique192),
  (V2K14MovingAffine21.part7[6], data191.complete valid191 unique191),
  (V2K14MovingAffine21.part7[7], data379.complete valid379 unique379)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part8[0], data91.complete valid91 unique91),
  (V2K14MovingAffine21.part8[1], data171.complete valid171 unique171),
  (V2K14MovingAffine21.part8[2], data87.complete valid87 unique87),
  (V2K14MovingAffine21.part8[3], data94.complete valid94 unique94),
  (V2K14MovingAffine21.part8[5], data73.complete valid73 unique73),
  (V2K14MovingAffine21.part8[6], data39.complete valid39 unique39)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part9[2], data174.complete valid174 unique174),
  (V2K14MovingAffine21.part9[3], data170.complete valid170 unique170),
  (V2K14MovingAffine21.part9[4], data79.complete valid79 unique79),
  (V2K14MovingAffine21.part9[5], data79.complete valid79 unique79),
  (V2K14MovingAffine21.part9[6], data79.complete valid79 unique79),
  (V2K14MovingAffine21.part9[7], data213.complete valid213 unique213)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part10[0], data79.complete valid79 unique79),
  (V2K14MovingAffine21.part10[1], data286.complete valid286 unique286),
  (V2K14MovingAffine21.part10[2], data213.complete valid213 unique213),
  (V2K14MovingAffine21.part10[3], data95.complete valid95 unique95),
  (V2K14MovingAffine21.part10[4], data79.complete valid79 unique79),
  (V2K14MovingAffine21.part10[5], data224.complete valid224 unique224)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part10 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part10[6], data224.complete valid224 unique224),
  (V2K14MovingAffine21.part10[7], data97.complete valid97 unique97),
  (V2K14MovingAffine21.part11[1], data359.complete valid359 unique359),
  (V2K14MovingAffine21.part11[3], data365.complete valid365 unique365),
  (V2K14MovingAffine21.part11[4], data365.complete valid365 unique365),
  (V2K14MovingAffine21.part11[5], data84.complete valid84 unique84)]
theorem part10_ok : part10.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part11 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part11[6], data213.complete valid213 unique213),
  (V2K14MovingAffine21.part12[1], data79.complete valid79 unique79),
  (V2K14MovingAffine21.part12[2], data381.complete valid381 unique381),
  (V2K14MovingAffine21.part12[3], data213.complete valid213 unique213),
  (V2K14MovingAffine21.part12[5], data313.complete valid313 unique313),
  (V2K14MovingAffine21.part12[6], data373.complete valid373 unique373)]
theorem part11_ok : part11.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part12 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part13[0], data368.complete valid368 unique368),
  (V2K14MovingAffine21.part13[1], data347.complete valid347 unique347),
  (V2K14MovingAffine21.part13[2], data129.complete valid129 unique129),
  (V2K14MovingAffine21.part13[3], data351.complete valid351 unique351),
  (V2K14MovingAffine21.part13[4], data353.complete valid353 unique353),
  (V2K14MovingAffine21.part13[5], data382.complete valid382 unique382)]
theorem part12_ok : part12.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part13 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part13[6], data386.complete valid386 unique386),
  (V2K14MovingAffine21.part13[7], data277.complete valid277 unique277),
  (V2K14MovingAffine21.part14[0], data348.complete valid348 unique348),
  (V2K14MovingAffine21.part14[1], data213.complete valid213 unique213),
  (V2K14MovingAffine21.part14[2], data358.complete valid358 unique358),
  (V2K14MovingAffine21.part14[3], data323.complete valid323 unique323)]
theorem part13_ok : part13.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part14 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part14[4], data347.complete valid347 unique347),
  (V2K14MovingAffine21.part14[5], data350.complete valid350 unique350),
  (V2K14MovingAffine21.part15[0], data195.complete valid195 unique195),
  (V2K14MovingAffine21.part15[1], data364.complete valid364 unique364),
  (V2K14MovingAffine21.part15[3], data186.complete valid186 unique186),
  (V2K14MovingAffine21.part15[4], data4.complete valid4 unique4)]
theorem part14_ok : part14.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part15 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine21.part15[5], data348.complete valid348 unique348),
  (V2K14MovingAffine21.part15[6], data372.complete valid372 unique372),
  (V2K14MovingAffine21.part15[7], data315.complete valid315 unique315)]
theorem part15_ok : part15.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok,part10_ok,part11_ok,part12_ok,part13_ok,part14_ok,part15_ok]
theorem count : bindings.length = 93 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine21.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows21
