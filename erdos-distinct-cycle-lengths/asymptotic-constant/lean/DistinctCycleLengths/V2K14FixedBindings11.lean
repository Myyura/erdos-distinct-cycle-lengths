module
public import DistinctCycleLengths.V2K14FixedAffine11
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14FixedBasis01
public import DistinctCycleLengths.V2K14FixedBasis02
public import DistinctCycleLengths.V2K14FixedBasis03
public import DistinctCycleLengths.V2K14FixedBasis04
public import DistinctCycleLengths.V2K14FixedBasis05
public import DistinctCycleLengths.V2K14FixedBasis06
public import DistinctCycleLengths.V2K14FixedBasis07
public import DistinctCycleLengths.V2K14FixedBasis08
public import DistinctCycleLengths.V2K14FixedBasis09
public import DistinctCycleLengths.V2K14FixedBasis10
public import DistinctCycleLengths.V2K14FixedBasis13
public import DistinctCycleLengths.V2K14FixedBasis15
public import DistinctCycleLengths.V2K14FixedBasis18
public import DistinctCycleLengths.V2K14FixedBasis19
public import DistinctCycleLengths.V2K14FixedBasis21
public import DistinctCycleLengths.V2K14FixedBasis22
public import DistinctCycleLengths.V2K14LargeBasis08
public import DistinctCycleLengths.V2K14LargeBasis28
public import DistinctCycleLengths.V2K14LargeBasis48
public import DistinctCycleLengths.V2K14LargeBasis69
public import DistinctCycleLengths.V2K14LargeBasis71
public import DistinctCycleLengths.V2K14MidShape021
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14MidShape050
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14MidShape077
public import DistinctCycleLengths.V2K14MidShape085
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14Shape22

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings11

open V2MaskGraph

set_option maxRecDepth 10000

def chunk0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows0[0], V2K14Moving.LargeSpectra.data195.complete V2K14Moving.LargeSpectra.valid195 V2K14Moving.LargeSpectra.unique195),
  (V2K14FixedAffine11.rows0[1], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine11.rows0[2], V2K14Moving.MidSpectra.shape77),
  (V2K14FixedAffine11.rows0[3], V2K14Moving.MidSpectra.shape77),
  (V2K14FixedAffine11.rows0[4], V2K14Moving.LargeSpectra.data114.complete V2K14Moving.LargeSpectra.valid114 V2K14Moving.LargeSpectra.unique114),
  (V2K14FixedAffine11.rows0[5], V2K14Moving.LargeSpectra.data32.complete V2K14Moving.LargeSpectra.valid32 V2K14Moving.LargeSpectra.unique32),
  (V2K14FixedAffine11.rows0[6], data18.complete valid18 unique18),
  (V2K14FixedAffine11.rows0[7], data18.complete valid18 unique18)]
private theorem ok0 : chunk0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows1[0], V2K14Moving.MidSpectra.shape21),
  (V2K14FixedAffine11.rows1[1], V2K14Moving.LargeSpectra.data277.complete V2K14Moving.LargeSpectra.valid277 V2K14Moving.LargeSpectra.unique277),
  (V2K14FixedAffine11.rows1[2], data23.complete valid23 unique23),
  (V2K14FixedAffine11.rows1[3], data26.complete valid26 unique26),
  (V2K14FixedAffine11.rows1[4], V2K14Moving.LargeSpectra.data193.complete V2K14Moving.LargeSpectra.valid193 V2K14Moving.LargeSpectra.unique193),
  (V2K14FixedAffine11.rows1[5], V2K14Moving.Spectra.shape87),
  (V2K14FixedAffine11.rows1[6], data86.complete valid86 unique86),
  (V2K14FixedAffine11.rows1[7], data86.complete valid86 unique86)]
private theorem ok1 : chunk1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows2[0], data74.complete valid74 unique74),
  (V2K14FixedAffine11.rows2[1], data33.complete valid33 unique33),
  (V2K14FixedAffine11.rows2[2], data32.complete valid32 unique32),
  (V2K14FixedAffine11.rows2[3], data32.complete valid32 unique32),
  (V2K14FixedAffine11.rows2[4], data52.complete valid52 unique52),
  (V2K14FixedAffine11.rows2[5], data19.complete valid19 unique19),
  (V2K14FixedAffine11.rows2[6], data61.complete valid61 unique61),
  (V2K14FixedAffine11.rows2[7], data61.complete valid61 unique61)]
private theorem ok2 : chunk2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows3[0], data61.complete valid61 unique61),
  (V2K14FixedAffine11.rows3[1], V2K14Moving.MidSpectra.shape32),
  (V2K14FixedAffine11.rows3[2], data72.complete valid72 unique72),
  (V2K14FixedAffine11.rows3[3], data72.complete valid72 unique72),
  (V2K14FixedAffine11.rows3[4], data86.complete valid86 unique86),
  (V2K14FixedAffine11.rows3[5], data17.complete valid17 unique17),
  (V2K14FixedAffine11.rows3[6], data12.complete valid12 unique12),
  (V2K14FixedAffine11.rows3[7], data11.complete valid11 unique11)]
private theorem ok3 : chunk3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows4[0], V2K14Moving.MidSpectra.shape21),
  (V2K14FixedAffine11.rows4[1], V2K14Moving.MidSpectra.shape85),
  (V2K14FixedAffine11.rows4[2], data7.complete valid7 unique7),
  (V2K14FixedAffine11.rows4[3], data7.complete valid7 unique7),
  (V2K14FixedAffine11.rows4[4], V2K14Moving.MidSpectra.shape32),
  (V2K14FixedAffine11.rows4[5], V2K14Moving.MidSpectra.shape32),
  (V2K14FixedAffine11.rows4[6], data16.complete valid16 unique16),
  (V2K14FixedAffine11.rows4[7], V2K14Moving.LargeSpectra.data193.complete V2K14Moving.LargeSpectra.valid193 V2K14Moving.LargeSpectra.unique193)]
private theorem ok4 : chunk4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows5[0], V2K14Moving.LargeSpectra.data193.complete V2K14Moving.LargeSpectra.valid193 V2K14Moving.LargeSpectra.unique193),
  (V2K14FixedAffine11.rows5[1], data26.complete valid26 unique26),
  (V2K14FixedAffine11.rows5[2], V2K14Moving.MidSpectra.shape50),
  (V2K14FixedAffine11.rows5[3], data90.complete valid90 unique90),
  (V2K14FixedAffine11.rows5[4], data75.complete valid75 unique75),
  (V2K14FixedAffine11.rows5[5], data78.complete valid78 unique78),
  (V2K14FixedAffine11.rows5[6], data14.complete valid14 unique14),
  (V2K14FixedAffine11.rows5[7], data14.complete valid14 unique14)]
private theorem ok5 : chunk5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows6[0], data35.complete valid35 unique35),
  (V2K14FixedAffine11.rows6[1], data5.complete valid5 unique5),
  (V2K14FixedAffine11.rows6[2], data22.complete valid22 unique22),
  (V2K14FixedAffine11.rows6[3], V2K14Moving.MidSpectra.shape61),
  (V2K14FixedAffine11.rows6[4], V2K14Moving.MidSpectra.shape61),
  (V2K14FixedAffine11.rows6[5], V2K14Moving.MidSpectra.shape61),
  (V2K14FixedAffine11.rows6[6], data36.complete valid36 unique36),
  (V2K14FixedAffine11.rows6[7], data40.complete valid40 unique40)]
private theorem ok6 : chunk6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine11.rows7[0], V2K14Moving.Spectra.shape88),
  (V2K14FixedAffine11.rows7[1], V2K14Moving.LargeSpectra.data286.complete V2K14Moving.LargeSpectra.valid286 V2K14Moving.LargeSpectra.unique286),
  (V2K14FixedAffine11.rows7[2], data34.complete valid34 unique34),
  (V2K14FixedAffine11.rows7[3], data37.complete valid37 unique37),
  (V2K14FixedAffine11.rows7[4], data10.complete valid10 unique10),
  (V2K14FixedAffine11.rows7[5], data15.complete valid15 unique15),
  (V2K14FixedAffine11.rows7[6], data31.complete valid31 unique31),
  (V2K14FixedAffine11.rows7[7], V2K14Moving.Spectra.shape20)]
private theorem ok7 : chunk7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7]
theorem source : bindings.map Prod.fst = V2K14FixedAffine11.rows := by rfl


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings11
