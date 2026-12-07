module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec64 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (2, 3), (7, 6)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 152), (8, 299), (9, 597), (10, 1030), (11, 2150)], [2150, 1030, 3168, 597, 2611, 1619, 3637, 299, 2381, 1325, 3403, 894, 2840, 1912, 152, 717, 2731, 1739, 3757, 435, 2517, 1461, 3539, 998, 2944, 2016]⟩
def shape64 : Spectrum.Verified := ⟨spec64, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec65 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (3, 2), (7, 6)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 152), (8, 299), (9, 597), (10, 1030), (11, 2150)], [2150, 1030, 3168, 597, 2611, 1619, 3637, 299, 2381, 1325, 3403, 894, 2840, 1912, 152, 717, 2731, 1739, 3757, 435, 2517, 1461, 3539, 998, 2944, 2016]⟩
def shape65 : Spectrum.Verified := ⟨spec65, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec66 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (2, 3), (6, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 152), (8, 333), (9, 563), (10, 1030), (11, 2150)], [2150, 1030, 3168, 563, 2645, 1589, 3667, 333, 2347, 1355, 3373, 894, 2840, 1912, 152, 683, 2765, 1709, 3787, 469, 2483, 1491, 3509, 998, 2944, 2016]⟩
def shape66 : Spectrum.Verified := ⟨spec66, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec67 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 6), (4, 3), (6, 7), (2, 5), (5, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 171), (8, 269), (9, 614), (10, 1043), (11, 2133)], [2133, 1043, 3142, 614, 2611, 1653, 3616, 269, 2392, 1310, 3403, 875, 2878, 1912, 171, 2302, 1208, 3309, 717, 2712, 1758, 3723, 422, 2547, 1461, 3552, 960, 2965, 3974]⟩
def shape67 : Spectrum.Verified := ⟨spec67, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
