module
public import DistinctCycleLengths.V2K14FixedAffine10
public import DistinctCycleLengths.V2RawBasisSound
public import DistinctCycleLengths.V2K14FixedBasis00
public import DistinctCycleLengths.V2K14FixedBasis01
public import DistinctCycleLengths.V2K14FixedBasis04
public import DistinctCycleLengths.V2K14FixedBasis07
public import DistinctCycleLengths.V2K14FixedBasis20
public import DistinctCycleLengths.V2K14FixedBasis22
public import DistinctCycleLengths.V2K14LargeBasis05
public import DistinctCycleLengths.V2K14LargeBasis08
public import DistinctCycleLengths.V2K14LargeBasis28
public import DistinctCycleLengths.V2K14LargeBasis36
public import DistinctCycleLengths.V2K14LargeBasis41
public import DistinctCycleLengths.V2K14LargeBasis48
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14Shape21

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings10

open V2MaskGraph

set_option maxRecDepth 10000

def chunk0 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows0[0], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows0[1], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows0[2], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows0[3], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows0[4], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows0[5], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows0[6], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows0[7], V2K14Moving.Spectra.shape86)]
private theorem ok0 : chunk0.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk1 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows1[0], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows1[1], V2K14Moving.Spectra.shape86),
  (V2K14FixedAffine10.rows1[2], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows1[3], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows1[4], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows1[5], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows1[6], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows1[7], data0.complete valid0 unique0)]
private theorem ok1 : chunk1.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk2 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows2[0], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows2[1], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows2[2], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows2[3], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows2[4], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows2[5], data0.complete valid0 unique0),
  (V2K14FixedAffine10.rows2[6], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows2[7], data2.complete valid2 unique2)]
private theorem ok2 : chunk2.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk3 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows3[0], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows3[1], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows3[2], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows3[3], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows3[4], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows3[5], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows3[6], data2.complete valid2 unique2),
  (V2K14FixedAffine10.rows3[7], data6.complete valid6 unique6)]
private theorem ok3 : chunk3.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk4 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows4[0], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows4[1], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows4[2], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows4[3], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows4[4], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows4[5], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows4[6], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows4[7], data6.complete valid6 unique6)]
private theorem ok4 : chunk4.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk5 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows5[0], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows5[1], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows5[2], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows5[3], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows5[4], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows5[5], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows5[6], data6.complete valid6 unique6),
  (V2K14FixedAffine10.rows5[7], V2K14Moving.LargeSpectra.data146.complete V2K14Moving.LargeSpectra.valid146 V2K14Moving.LargeSpectra.unique146)]
private theorem ok5 : chunk5.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk6 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows6[0], V2K14Moving.LargeSpectra.data165.complete V2K14Moving.LargeSpectra.valid165 V2K14Moving.LargeSpectra.unique165),
  (V2K14FixedAffine10.rows6[1], V2K14Moving.LargeSpectra.data22.complete V2K14Moving.LargeSpectra.valid22 V2K14Moving.LargeSpectra.unique22),
  (V2K14FixedAffine10.rows6[2], V2K14Moving.LargeSpectra.data114.complete V2K14Moving.LargeSpectra.valid114 V2K14Moving.LargeSpectra.unique114),
  (V2K14FixedAffine10.rows6[3], data89.complete valid89 unique89),
  (V2K14FixedAffine10.rows6[4], data4.complete valid4 unique4),
  (V2K14FixedAffine10.rows6[5], data19.complete valid19 unique19),
  (V2K14FixedAffine10.rows6[6], data81.complete valid81 unique81),
  (V2K14FixedAffine10.rows6[7], V2K14Moving.LargeSpectra.data22.complete V2K14Moving.LargeSpectra.valid22 V2K14Moving.LargeSpectra.unique22)]
private theorem ok6 : chunk6.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def chunk7 : List (AffineRow × Spectrum.Verified) := [
  (V2K14FixedAffine10.rows7[0], V2K14Moving.LargeSpectra.data146.complete V2K14Moving.LargeSpectra.valid146 V2K14Moving.LargeSpectra.unique146),
  (V2K14FixedAffine10.rows7[1], V2K14Moving.MidSpectra.shape61),
  (V2K14FixedAffine10.rows7[2], V2K14Moving.LargeSpectra.data32.complete V2K14Moving.LargeSpectra.valid32 V2K14Moving.LargeSpectra.unique32),
  (V2K14FixedAffine10.rows7[3], V2K14Moving.LargeSpectra.data193.complete V2K14Moving.LargeSpectra.valid193 V2K14Moving.LargeSpectra.unique193),
  (V2K14FixedAffine10.rows7[4], data31.complete valid31 unique31),
  (V2K14FixedAffine10.rows7[5], data31.complete valid31 unique31),
  (V2K14FixedAffine10.rows7[6], V2K14Moving.MidSpectra.shape39),
  (V2K14FixedAffine10.rows7[7], V2K14Moving.LargeSpectra.data193.complete V2K14Moving.LargeSpectra.valid193 V2K14Moving.LargeSpectra.unique193)]
private theorem ok7 : chunk7.all (fun p => Spectrum.aligned p.1 p.2) := by decide +kernel

def bindings := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7
theorem aligned : bindings.all (fun p => Spectrum.aligned p.1 p.2) = true := by
  simp [bindings,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7]
theorem source : bindings.map Prod.fst = V2K14FixedAffine10.rows := by rfl


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum.V2K14FixedBindings10
