module
public import DistinctCycleLengths.V2K14FixedAffine12
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14FixedBasis00
public import DistinctCycleLengths.V2K14FixedBasis02
public import DistinctCycleLengths.V2K14FixedBasis03
public import DistinctCycleLengths.V2K14FixedBasis06
public import DistinctCycleLengths.V2K14FixedBasis07
public import DistinctCycleLengths.V2K14FixedBasis09
public import DistinctCycleLengths.V2K14FixedBasis10
public import DistinctCycleLengths.V2K14FixedBasis11
public import DistinctCycleLengths.V2K14FixedBasis12
public import DistinctCycleLengths.V2K14FixedBasis13
public import DistinctCycleLengths.V2K14FixedBasis14
public import DistinctCycleLengths.V2K14FixedBasis16
public import DistinctCycleLengths.V2K14FixedBasis17
public import DistinctCycleLengths.V2K14FixedBasis18
public import DistinctCycleLengths.V2K14FixedBasis19
public import DistinctCycleLengths.V2K14FixedBasis20
public import DistinctCycleLengths.V2K14FixedBasis21
public import DistinctCycleLengths.V2K14FixedBasis26
public import DistinctCycleLengths.V2K14FixedBasis27
public import DistinctCycleLengths.V2K14LargeBasis08
public import DistinctCycleLengths.V2K14LargeBasis59
public import DistinctCycleLengths.V2K14LargeBasis70
public import DistinctCycleLengths.V2K14LargeBasis71
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14Shape29

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings12

open V2MaskGraph

set_option maxRecDepth 10000

def chunk0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows0[0], V2K14Moving.LargeSpectra.data286.complete V2K14Moving.LargeSpectra.valid286 V2K14Moving.LargeSpectra.unique286),
  (V2K14FixedAffine12.rows0[1], data80.complete valid80 unique80),
  (V2K14FixedAffine12.rows0[2], data79.complete valid79 unique79),
  (V2K14FixedAffine12.rows0[3], data38.complete valid38 unique38),
  (V2K14FixedAffine12.rows0[4], data39.complete valid39 unique39),
  (V2K14FixedAffine12.rows0[5], data42.complete valid42 unique42),
  (V2K14FixedAffine12.rows0[6], V2K14Moving.MidSpectra.shape32),
  (V2K14FixedAffine12.rows0[7], data13.complete valid13 unique13)]
private theorem ok0 : chunk0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows1[0], data3.complete valid3 unique3),
  (V2K14FixedAffine12.rows1[1], V2K14Moving.Spectra.shape118),
  (V2K14FixedAffine12.rows1[2], data110.complete valid110 unique110),
  (V2K14FixedAffine12.rows1[3], data110.complete valid110 unique110),
  (V2K14FixedAffine12.rows1[4], data109.complete valid109 unique109),
  (V2K14FixedAffine12.rows1[5], data41.complete valid41 unique41),
  (V2K14FixedAffine12.rows1[6], data43.complete valid43 unique43),
  (V2K14FixedAffine12.rows1[7], data43.complete valid43 unique43)]
private theorem ok1 : chunk1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows2[0], data43.complete valid43 unique43),
  (V2K14FixedAffine12.rows2[1], data50.complete valid50 unique50),
  (V2K14FixedAffine12.rows2[2], data68.complete valid68 unique68),
  (V2K14FixedAffine12.rows2[3], data104.complete valid104 unique104),
  (V2K14FixedAffine12.rows2[4], data77.complete valid77 unique77),
  (V2K14FixedAffine12.rows2[5], data25.complete valid25 unique25),
  (V2K14FixedAffine12.rows2[6], data30.complete valid30 unique30),
  (V2K14FixedAffine12.rows2[7], data9.complete valid9 unique9)]
private theorem ok2 : chunk2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows3[0], data67.complete valid67 unique67),
  (V2K14FixedAffine12.rows3[1], data71.complete valid71 unique71),
  (V2K14FixedAffine12.rows3[2], data57.complete valid57 unique57),
  (V2K14FixedAffine12.rows3[3], data57.complete valid57 unique57),
  (V2K14FixedAffine12.rows3[4], data51.complete valid51 unique51),
  (V2K14FixedAffine12.rows3[5], V2K14Moving.Spectra.shape21),
  (V2K14FixedAffine12.rows3[6], data49.complete valid49 unique49),
  (V2K14FixedAffine12.rows3[7], data49.complete valid49 unique49)]
private theorem ok3 : chunk3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows4[0], data69.complete valid69 unique69),
  (V2K14FixedAffine12.rows4[1], data73.complete valid73 unique73),
  (V2K14FixedAffine12.rows4[2], data55.complete valid55 unique55),
  (V2K14FixedAffine12.rows4[3], V2K14Moving.Spectra.shape0),
  (V2K14FixedAffine12.rows4[4], V2K14Moving.Spectra.shape21),
  (V2K14FixedAffine12.rows4[5], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows4[6], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows4[7], V2K14Moving.Spectra.shape115)]
private theorem ok4 : chunk4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows5[0], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows5[1], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows5[2], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows5[3], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows5[4], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows5[5], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows5[6], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows5[7], V2K14Moving.LargeSpectra.data281.complete V2K14Moving.LargeSpectra.valid281 V2K14Moving.LargeSpectra.unique281)]
private theorem ok5 : chunk5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows6[0], V2K14Moving.LargeSpectra.data238.complete V2K14Moving.LargeSpectra.valid238 V2K14Moving.LargeSpectra.unique238),
  (V2K14FixedAffine12.rows6[1], data58.complete valid58 unique58),
  (V2K14FixedAffine12.rows6[2], V2K14Moving.Spectra.shape21),
  (V2K14FixedAffine12.rows6[3], V2K14Moving.Spectra.shape21),
  (V2K14FixedAffine12.rows6[4], data86.complete valid86 unique86),
  (V2K14FixedAffine12.rows6[5], data52.complete valid52 unique52),
  (V2K14FixedAffine12.rows6[6], data56.complete valid56 unique56),
  (V2K14FixedAffine12.rows6[7], V2K14Moving.Spectra.shape115)]
private theorem ok6 : chunk6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine12.rows7[0], V2K14Moving.Spectra.shape115),
  (V2K14FixedAffine12.rows7[1], V2K14Moving.LargeSpectra.data32.complete V2K14Moving.LargeSpectra.valid32 V2K14Moving.LargeSpectra.unique32),
  (V2K14FixedAffine12.rows7[2], V2K14Moving.LargeSpectra.data32.complete V2K14Moving.LargeSpectra.valid32 V2K14Moving.LargeSpectra.unique32),
  (V2K14FixedAffine12.rows7[3], data58.complete valid58 unique58),
  (V2K14FixedAffine12.rows7[4], data58.complete valid58 unique58),
  (V2K14FixedAffine12.rows7[5], data54.complete valid54 unique54),
  (V2K14FixedAffine12.rows7[6], data46.complete valid46 unique46),
  (V2K14FixedAffine12.rows7[7], data48.complete valid48 unique48)]
private theorem ok7 : chunk7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7]
theorem source : bindings.map Prod.fst = V2K14FixedAffine12.rows := by rfl


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings12
