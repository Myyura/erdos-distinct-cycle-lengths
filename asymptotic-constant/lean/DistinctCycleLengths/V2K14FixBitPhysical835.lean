module
public import DistinctCycleLengths.V2K14FixBitChecks835
public import DistinctCycleLengths.V2K14FixedAffine13
public import DistinctCycleLengths.V2K14FixedBitBinding
public import DistinctCycleLengths.V2FixedBitThreeEdges

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows

open FixedBitSlice V2K14Fixed
set_option maxRecDepth 16000
def bound835 : CutBinding := ⟨V2K14FixedAffine13.rows0[3],shape47,selection47,65536,32,encoded835,groups835⟩
theorem boundValid835 : bound835.Covered := by
  refine ⟨V2K14Fixed.AffineSpectrum.valid44,V2K14Fixed.AffineSpectrum.unique44,by decide +kernel,by decide +kernel,(trimmed_masks shape47 V2K14Fixed.AffineSpectrum.valid44 V2K14Fixed.AffineSpectrum.unique44 ⟨9,by decide +kernel⟩ ⟨8,by decide +kernel⟩ ⟨15,by decide +kernel⟩ ⟨16,by decide +kernel⟩ (by decide) (by decide) (by decide) (by unfold hasEnd; decide +kernel) (by unfold hasEnd; decide +kernel) (by unfold hasEnd; decide +kernel) _ cut47),
    by decide +kernel,by decide +kernel,code835,by decide +kernel,ordered835,?_,completeCounts835⟩
  exact total835.trans sizes835.symm

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine.BitRows
