module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec68 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (3, 6), (5, 2), (5, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 171), (8, 333), (9, 550), (10, 1043), (11, 2133)], [2133, 1043, 3142, 550, 2675, 1589, 3680, 333, 2328, 1374, 3339, 875, 1912, 3885, 171, 2302, 1208, 3309, 653, 2776, 1694, 3787, 486, 2483, 1525, 3488, 960, 2965, 3974]⟩
def shape68 : Spectrum.Verified := ⟨spec68, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec69 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (6, 3), (2, 5), (5, 7)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 171), (8, 333), (9, 550), (10, 1043), (11, 2133)], [2133, 1043, 3142, 550, 2675, 1589, 3680, 333, 2328, 1374, 3339, 875, 1912, 3885, 171, 2302, 1208, 3309, 653, 2776, 1694, 3787, 486, 2483, 1525, 3488, 960, 2965, 3974]⟩
def shape69 : Spectrum.Verified := ⟨spec69, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec70 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 7), (4, 5), (7, 6), (2, 3), (6, 5)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 205), (8, 280), (9, 614), (10, 1030), (11, 2099)], [2099, 1030, 3125, 614, 2645, 1632, 3667, 280, 2347, 3373, 2893, 3915, 205, 2302, 1227, 3320, 683, 2712, 1709, 469, 2534, 1491, 3552, 947, 2944, 1973]⟩
def shape70 : Spectrum.Verified := ⟨spec70, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec71 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 7), (4, 6), (7, 5), (2, 5), (6, 3)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 205), (8, 299), (9, 597), (10, 1043), (11, 2086)], [2086, 1043, 3125, 597, 2675, 1606, 3680, 299, 2317, 1336, 3358, 894, 2904, 1901, 3915, 205, 2283, 1246, 3320, 664, 1675, 3757, 486, 2496, 1525, 947, 2965, 1952, 3974]⟩
def shape71 : Spectrum.Verified := ⟨spec71, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
