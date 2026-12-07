module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec28 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 2), (4, 3), (6, 3), (6, 5)]⟩, [50, 68, 8, 16, 32, 64],
  [(6, 75), (7, 141), (8, 294), (9, 563)], [563, 294, 789, 141, 702, 427, 920, 75, 632, 365, 862, 198, 757, 480, 979]⟩
def shape28 : Spectrum.Verified := ⟨spec28, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec29 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (1, 2), (4, 3), (6, 5), (6, 4)]⟩, [18, 36, 72, 16, 32, 64],
  [(6, 67), (7, 141), (8, 310), (9, 557)], [557, 310, 795, 141, 672, 443, 918, 67, 622, 373, 856, 206, 504, 981]⟩
def shape29 : Spectrum.Verified := ⟨spec29, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec30 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (2, 3), (5, 6), (4, 5), (4, 6)]⟩, [18, 36, 72, 16, 32, 64],
  [(6, 70), (7, 182), (8, 283), (9, 557)], [557, 283, 822, 182, 667, 429, 896, 70, 619, 349, 880, 240, 733, 491]⟩
def shape30 : Spectrum.Verified := ⟨spec30, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec31 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (5, 6), (5, 4), (2, 4), (3, 1)]⟩, [18, 36, 72, 16, 32, 64],
  [(6, 118), (7, 155), (8, 267), (9, 517)], [517, 267, 782, 155, 670, 400, 118, 627, 381, 888, 237, 744, 486, 995]⟩
def shape31 : Spectrum.Verified := ⟨spec31, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
