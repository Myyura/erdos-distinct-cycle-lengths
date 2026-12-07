module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec12 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (3, 5), (1, 3), (4, 5), (4, 2)]⟩, [18, 4, 40, 16, 32],
  [(5, 37), (6, 93), (7, 139)], [139, 93, 214, 37, 174, 120, 243]⟩
def shape12 : Spectrum.Verified := ⟨spec12, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec13 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (3, 5), (3, 1), (4, 5), (4, 2)]⟩, [18, 4, 40, 16, 32],
  [(5, 37), (6, 93), (7, 139)], [139, 93, 214, 37, 174, 120, 243]⟩
def shape13 : Spectrum.Verified := ⟨spec13, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec14 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 5), (3, 4), (2, 4)]⟩, [26, 36, 8, 16, 32],
  [(5, 55), (6, 76), (7, 139)], [139, 76, 199, 55, 188, 123, 240]⟩
def shape14 : Spectrum.Verified := ⟨spec14, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec15 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 3), (2, 5), (4, 3), (4, 5)]⟩, [50, 4, 8, 16, 32],
  [(5, 38), (6, 83), (7, 141), (8, 280)], [280, 141, 405, 83, 331, 222, 454, 38, 171, 435, 117, 365, 248, 480]⟩
def shape15 : Spectrum.Verified := ⟨spec15, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
