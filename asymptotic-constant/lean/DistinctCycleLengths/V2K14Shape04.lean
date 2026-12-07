module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec16 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 3), (4, 5), (3, 5)]⟩, [50, 4, 8, 16, 32],
  [(5, 43), (6, 70), (7, 152), (8, 277)], [277, 152, 397, 70, 339, 459, 43, 318, 179, 422, 109, 376, 245, 480]⟩
def shape16 : Spectrum.Verified := ⟨spec16, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec17 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]⟩, [50, 4, 8, 16, 32],
  [(5, 43), (6, 83), (7, 141), (8, 277)], [277, 141, 408, 83, 326, 222, 459, 43, 318, 166, 435, 120, 365, 245, 480]⟩
def shape17 : Spectrum.Verified := ⟨spec17, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec18 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (4, 3), (5, 3)]⟩, [50, 4, 8, 16, 32],
  [(5, 43), (6, 83), (7, 141), (8, 277)], [277, 141, 408, 83, 326, 222, 459, 43, 318, 166, 435, 120, 365, 245, 480]⟩
def shape18 : Spectrum.Verified := ⟨spec18, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec19 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 5), (2, 3), (4, 5), (4, 3)]⟩, [50, 4, 8, 16, 32],
  [(5, 51), (6, 70), (7, 152), (8, 269)], [269, 152, 405, 70, 331, 467, 51, 318, 171, 422, 117, 376, 237, 480]⟩
def shape19 : Spectrum.Verified := ⟨spec19, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
