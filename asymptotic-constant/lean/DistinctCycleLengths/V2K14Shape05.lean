module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec20 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (4, 2), (4, 3), (2, 5), (3, 5)]⟩, [50, 4, 8, 16, 32],
  [(5, 43), (6, 77), (7, 147), (8, 277)], [277, 147, 390, 77, 344, 222, 459, 43, 318, 184, 429, 102, 371, 245, 480]⟩
def shape20 : Spectrum.Verified := ⟨spec20, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec21 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (4, 2), (4, 3), (5, 2), (5, 3)]⟩, [50, 4, 8, 16, 32],
  [(5, 43), (6, 77), (7, 147), (8, 277)], [277, 147, 390, 77, 344, 222, 459, 43, 318, 184, 429, 102, 371, 245, 480]⟩
def shape21 : Spectrum.Verified := ⟨spec21, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec22 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (4, 5), (2, 5), (2, 3), (4, 3)]⟩, [50, 4, 8, 16, 32],
  [(5, 56), (6, 83), (7, 134), (8, 269)], [269, 134, 395, 83, 350, 213, 472, 56, 309, 435, 107, 358, 237, 480]⟩
def shape22 : Spectrum.Verified := ⟨spec22, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec23 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (4, 5), (4, 2), (2, 3), (3, 5)]⟩, [50, 4, 8, 16, 32],
  [(5, 56), (6, 75), (7, 134), (8, 277)], [277, 134, 403, 75, 350, 205, 472, 56, 301, 427, 115, 358, 245, 480]⟩
def shape23 : Spectrum.Verified := ⟨spec23, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
