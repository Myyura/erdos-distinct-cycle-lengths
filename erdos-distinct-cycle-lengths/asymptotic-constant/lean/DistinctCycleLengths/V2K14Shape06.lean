module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec24 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (2, 3), (4, 5), (4, 6)]⟩, [18, 36, 72, 16, 32, 64],
  [(6, 70), (7, 155), (8, 301)], [301, 155, 438, 70, 363, 221, 496]⟩
def shape24 : Spectrum.Verified := ⟨spec24, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec25 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (4, 2), (4, 5), (1, 3), (3, 5)]⟩, [18, 36, 8, 16, 32],
  [(5, 43), (6, 91), (7, 133), (8, 278)], [278, 133, 403, 91, 333, 222, 456, 43, 317, 174, 440, 112, 358, 483]⟩
def shape25 : Spectrum.Verified := ⟨spec25, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec26 : Spectrum := ⟨⟨5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (5, 4), (5, 3), (1, 2), (4, 3)]⟩, [18, 36, 8, 16, 32],
  [(5, 59), (6, 86), (7, 131), (8, 269)], [269, 131, 398, 86, 347, 213, 472, 59, 310, 184, 437, 109, 352, 238]⟩
def shape26 : Spectrum.Verified := ⟨spec26, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec27 : Spectrum := ⟨⟨6, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (5, 3), (4, 3), (4, 6)]⟩, [26, 100, 8, 16, 32, 64],
  [(6, 87), (7, 140), (8, 299)], [299, 140, 423, 87, 380, 219, 496]⟩
def shape27 : Spectrum.Verified := ⟨spec27, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
