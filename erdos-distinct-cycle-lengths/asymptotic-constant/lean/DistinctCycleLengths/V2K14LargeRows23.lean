module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14LargeBasis00
public import DistinctCycleLengths.V2K14LargeBasis02
public import DistinctCycleLengths.V2K14LargeBasis03
public import DistinctCycleLengths.V2K14LargeBasis04
public import DistinctCycleLengths.V2K14LargeBasis05
public import DistinctCycleLengths.V2K14LargeBasis07
public import DistinctCycleLengths.V2K14LargeBasis08
public import DistinctCycleLengths.V2K14LargeBasis11
public import DistinctCycleLengths.V2K14LargeBasis14
public import DistinctCycleLengths.V2K14LargeBasis16
public import DistinctCycleLengths.V2K14LargeBasis17
public import DistinctCycleLengths.V2K14LargeBasis28
public import DistinctCycleLengths.V2K14LargeBasis30
public import DistinctCycleLengths.V2K14LargeBasis32
public import DistinctCycleLengths.V2K14LargeBasis33
public import DistinctCycleLengths.V2K14LargeBasis34
public import DistinctCycleLengths.V2K14LargeBasis36
public import DistinctCycleLengths.V2K14LargeBasis37
public import DistinctCycleLengths.V2K14LargeBasis39
public import DistinctCycleLengths.V2K14LargeBasis40
public import DistinctCycleLengths.V2K14LargeBasis41
public import DistinctCycleLengths.V2K14LargeBasis43
public import DistinctCycleLengths.V2K14LargeBasis44
public import DistinctCycleLengths.V2K14LargeBasis48
public import DistinctCycleLengths.V2K14LargeBasis49
public import DistinctCycleLengths.V2K14LargeBasis50
public import DistinctCycleLengths.V2K14LargeBasis52
public import DistinctCycleLengths.V2K14LargeBasis53
public import DistinctCycleLengths.V2K14LargeBasis56
public import DistinctCycleLengths.V2K14LargeBasis57
public import DistinctCycleLengths.V2K14LargeBasis64
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis70
public import DistinctCycleLengths.V2K14LargeBasis73
public import DistinctCycleLengths.V2K14LargeBasis79
public import DistinctCycleLengths.V2K14LargeBasis88
public import DistinctCycleLengths.V2K14LargeBasis94

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows23

open V2MaskGraph V2K14Fixed

set_option maxRecDepth 10000

def part0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part0[2], data318.complete valid318 unique318),
  (V2K14MovingAffine23.part0[4], data16.complete valid16 unique16),
  (V2K14MovingAffine23.part0[5], data293.complete valid293 unique293),
  (V2K14MovingAffine23.part0[6], data200.complete valid200 unique200),
  (V2K14MovingAffine23.part0[7], data59.complete valid59 unique59),
  (V2K14MovingAffine23.part1[1], data194.complete valid194 unique194)]
theorem part0_ok : part0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part1[4], data32.complete valid32 unique32),
  (V2K14MovingAffine23.part1[6], data3.complete valid3 unique3),
  (V2K14MovingAffine23.part1[7], data146.complete valid146 unique146),
  (V2K14MovingAffine23.part2[0], data128.complete valid128 unique128),
  (V2K14MovingAffine23.part2[2], data280.complete valid280 unique280),
  (V2K14MovingAffine23.part2[3], data228.complete valid228 unique228)]
theorem part1_ok : part1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part2[4], data28.complete valid28 unique28),
  (V2K14MovingAffine23.part2[5], data15.complete valid15 unique15),
  (V2K14MovingAffine23.part2[6], data280.complete valid280 unique280),
  (V2K14MovingAffine23.part3[0], data34.complete valid34 unique34),
  (V2K14MovingAffine23.part3[2], data202.complete valid202 unique202),
  (V2K14MovingAffine23.part3[4], data179.complete valid179 unique179)]
theorem part2_ok : part2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part3[5], data226.complete valid226 unique226),
  (V2K14MovingAffine23.part3[7], data277.complete valid277 unique277),
  (V2K14MovingAffine23.part4[0], data22.complete valid22 unique22),
  (V2K14MovingAffine23.part4[3], data160.complete valid160 unique160),
  (V2K14MovingAffine23.part4[5], data120.complete valid120 unique120),
  (V2K14MovingAffine23.part4[6], data256.complete valid256 unique256)]
theorem part3_ok : part3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part5[0], data319.complete valid319 unique319),
  (V2K14MovingAffine23.part5[1], data179.complete valid179 unique179),
  (V2K14MovingAffine23.part5[2], data30.complete valid30 unique30),
  (V2K14MovingAffine23.part5[4], data68.complete valid68 unique68),
  (V2K14MovingAffine23.part5[5], data277.complete valid277 unique277),
  (V2K14MovingAffine23.part6[0], data212.complete valid212 unique212)]
theorem part4_ok : part4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part6[3], data208.complete valid208 unique208),
  (V2K14MovingAffine23.part6[5], data278.complete valid278 unique278),
  (V2K14MovingAffine23.part6[6], data22.complete valid22 unique22),
  (V2K14MovingAffine23.part6[7], data146.complete valid146 unique146),
  (V2K14MovingAffine23.part7[0], data114.complete valid114 unique114),
  (V2K14MovingAffine23.part7[1], data146.complete valid146 unique146)]
theorem part5_ok : part5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part7[2], data158.complete valid158 unique158),
  (V2K14MovingAffine23.part7[3], data175.complete valid175 unique175),
  (V2K14MovingAffine23.part7[4], data317.complete valid317 unique317),
  (V2K14MovingAffine23.part7[5], data198.complete valid198 unique198),
  (V2K14MovingAffine23.part7[7], data146.complete valid146 unique146),
  (V2K14MovingAffine23.part8[0], data22.complete valid22 unique22)]
theorem part6_ok : part6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part8[1], data175.complete valid175 unique175),
  (V2K14MovingAffine23.part8[3], data44.complete valid44 unique44),
  (V2K14MovingAffine23.part8[5], data132.complete valid132 unique132),
  (V2K14MovingAffine23.part9[0], data167.complete valid167 unique167),
  (V2K14MovingAffine23.part9[1], data28.complete valid28 unique28),
  (V2K14MovingAffine23.part9[2], data135.complete valid135 unique135)]
theorem part7_ok : part7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part8 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part9[3], data316.complete valid316 unique316),
  (V2K14MovingAffine23.part9[5], data10.complete valid10 unique10),
  (V2K14MovingAffine23.part10[0], data151.complete valid151 unique151),
  (V2K14MovingAffine23.part10[2], data157.complete valid157 unique157),
  (V2K14MovingAffine23.part10[4], data377.complete valid377 unique377),
  (V2K14MovingAffine23.part10[5], data165.complete valid165 unique165)]
theorem part8_ok : part8.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def part9 : List (AffineRow × Spectrum.Verified) := [
  (V2K14MovingAffine23.part11[0], data11.complete valid11 unique11),
  (V2K14MovingAffine23.part11[1], data136.complete valid136 unique136),
  (V2K14MovingAffine23.part11[2], data66.complete valid66 unique66),
  (V2K14MovingAffine23.part11[3], data352.complete valid352 unique352)]
theorem part9_ok : part9.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings : List (AffineRow × Spectrum.Verified) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,part0_ok,part1_ok,part2_ok,part3_ok,part4_ok,part5_ok,part6_ok,part7_ok,part8_ok,part9_ok]
theorem count : bindings.length = 58 := by decide +kernel
theorem source_rows : bindings.map Prod.fst =
    V2K14MovingAffine23.rows.filter (fun r => 21 < r.edges) := by rfl

end DistinctCycleLengths.V2K14Moving.LargeSpectra.V2K14LargeRows23
