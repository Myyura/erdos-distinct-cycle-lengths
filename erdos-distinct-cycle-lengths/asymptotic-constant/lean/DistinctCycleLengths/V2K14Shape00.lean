module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec0 : Spectrum := ⟨⟨3, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩, [2, 4, 8],
  [(3, 11), (4, 21), (5, 38)], [38, 21, 51, 11, 45, 30, 56]⟩
def shape0 : Spectrum.Verified := ⟨spec0, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec1 : Spectrum := ⟨⟨3, [(0, 1), (0, 2), (0, 3), (1, 3), (1, 2), (3, 2)]⟩, [2, 4, 8],
  [(3, 13), (4, 19), (5, 38)], [38, 19, 53, 13, 43, 30, 56]⟩
def shape1 : Spectrum.Verified := ⟨spec1, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec2 : Spectrum := ⟨⟨3, [(0, 1), (0, 2), (0, 3), (1, 3), (3, 2), (1, 2)]⟩, [2, 4, 8],
  [(3, 13), (4, 22), (5, 35)], [35, 22, 53, 13, 46, 27, 56]⟩
def shape2 : Spectrum.Verified := ⟨spec2, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec3 : Spectrum := ⟨⟨3, [(0, 1), (0, 2), (0, 3), (2, 1), (2, 3), (1, 3)]⟩, [2, 4, 8],
  [(3, 11), (4, 22), (5, 37)], [37, 22, 51, 11, 46, 29, 56]⟩
def shape3 : Spectrum.Verified := ⟨spec3, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
