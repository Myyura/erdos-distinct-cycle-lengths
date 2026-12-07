module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec8 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (1, 2), (3, 5), (3, 4)]⟩, [18, 36, 8, 16, 32],
  [(5, 35), (6, 86), (7, 141)], [141, 86, 219, 35, 174, 117, 248]⟩
def shape8 : Spectrum.Verified := ⟨spec8, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec9 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (1, 2), (4, 3), (4, 5)]⟩, [18, 36, 8, 16, 32],
  [(5, 35), (6, 77), (7, 155)], [155, 77, 214, 35, 184, 110, 245]⟩
def shape9 : Spectrum.Verified := ⟨spec9, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec10 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (1, 2), (5, 3), (5, 4)]⟩, [18, 36, 8, 16, 32],
  [(5, 35), (6, 86), (7, 155)], [155, 86, 205, 35, 184, 117, 238]⟩
def shape10 : Spectrum.Verified := ⟨spec10, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec11 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (2, 3), (4, 3), (4, 5)]⟩, [18, 36, 8, 16, 32],
  [(5, 38), (6, 77), (7, 155)], [155, 77, 214, 38, 189, 107, 240]⟩
def shape11 : Spectrum.Verified := ⟨spec11, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
