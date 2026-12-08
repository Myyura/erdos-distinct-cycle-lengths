module
public import DistinctCycleLengths.V2K14FixBitChecks059
public import DistinctCycleLengths.V2K14FixedAffine00
public import DistinctCycleLengths.V2K14FixedBitBinding

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows

open FixedBitSlice V2K14Fixed
set_option maxRecDepth 16000
def bound59 : CutBinding := ⟨V2K14FixedAffine00.rows7[3],shape68,selection68,16384,28,encoded59,groups59⟩
theorem boundValid59 : bound59.Valid := by
  refine ⟨V2K14Fixed.AffineSpectrum.valid64,V2K14Fixed.AffineSpectrum.unique64,by decide +kernel,by decide +kernel,cut68,
    by decide +kernel,by decide +kernel,code59,by decide +kernel,ordered59,?_,completeCounts59⟩
  exact total59.trans sizes59.symm

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows
