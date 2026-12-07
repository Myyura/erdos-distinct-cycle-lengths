module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec4 : Spectrum := ⟨⟨3, [(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)]⟩, [2, 4, 8],
  [(3, 14), (4, 21), (5, 35)], [35, 21, 54, 14, 45, 27, 56]⟩
def shape4 : Spectrum.Verified := ⟨spec4, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec5 : Spectrum := ⟨⟨3, [(0, 1), (0, 2), (0, 3), (2, 3), (3, 1), (1, 2)]⟩, [2, 4, 8],
  [(3, 14), (4, 21), (5, 35)], [35, 21, 54, 14, 45, 27, 56]⟩
def shape5 : Spectrum.Verified := ⟨spec5, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec6 : Spectrum := ⟨⟨3, [(0, 1), (0, 2), (0, 3), (3, 2), (3, 1), (2, 1)]⟩, [2, 4, 8],
  [(3, 14), (4, 21), (5, 35)], [35, 21, 54, 14, 45, 27, 56]⟩
def shape6 : Spectrum.Verified := ⟨spec6, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec7 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (1, 2), (3, 4), (3, 5)]⟩, [18, 36, 8, 16, 32],
  [(5, 35), (6, 77), (7, 150)], [150, 77, 219, 35, 181, 110, 248]⟩
def shape7 : Spectrum.Verified := ⟨spec7, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
