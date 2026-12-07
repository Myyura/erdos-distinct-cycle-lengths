module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec32 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (4, 6), (1, 2), (3, 4), (5, 6), (5, 3)]⟩, [82, 36, 8, 80, 32, 64],
  [(6, 67), (7, 141), (8, 315), (9, 534)], [534, 315, 813, 141, 667, 438, 928, 67, 597, 376, 878, 206, 728, 501]⟩
def shape32 : Spectrum.Verified := ⟨spec32, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec33 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 4), (5, 6), (6, 4)]⟩, [26, 100, 8, 16, 32, 64],
  [(6, 87), (7, 140), (8, 304), (9, 555)], [555, 304, 795, 140, 679, 919, 87, 636, 359, 844, 219, 752, 491, 960]⟩
def shape33 : Spectrum.Verified := ⟨spec33, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec34 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩, [26, 100, 8, 16, 32, 64],
  [(6, 87), (7, 167), (8, 283), (9, 555)], [555, 283, 816, 167, 652, 444, 919, 87, 636, 332, 871, 240, 731, 491, 960]⟩
def shape34 : Spectrum.Verified := ⟨spec34, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec35 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 6), (5, 3), (5, 6), (6, 4), (2, 4)]⟩, [90, 36, 72, 16, 32, 64],
  [(6, 87), (7, 183), (8, 300), (9, 523)], [523, 300, 807, 183, 700, 411, 912, 87, 604, 379, 880, 224, 460, 967]⟩
def shape35 : Spectrum.Verified := ⟨spec35, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
