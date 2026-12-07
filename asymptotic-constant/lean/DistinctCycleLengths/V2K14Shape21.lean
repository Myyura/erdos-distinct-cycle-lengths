module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec84 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (2, 5), (3, 4), (3, 6), (7, 5), (6, 7)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 147), (8, 269), (9, 550), (10, 1112), (11, 2155)], [2155, 1112, 3123, 550, 2637, 3605, 269, 2406, 1365, 3390, 811, 2880, 1907, 3864, 147, 2296, 1227, 3232, 693, 2782, 1773, 3718, 414, 2549, 1478, 952, 2016, 3979]⟩
def shape84 : Spectrum.Verified := ⟨spec84, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec85 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (2, 5), (6, 7), (6, 3), (7, 5), (4, 3)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 147), (8, 363), (9, 550), (10, 1112), (11, 2061)], [2061, 1112, 3157, 550, 2603, 3699, 363, 2406, 1331, 3390, 845, 2880, 1813, 3864, 147, 2206, 1227, 3270, 693, 2744, 1773, 3808, 504, 2549, 1440, 990, 1926, 3979]⟩
def shape85 : Spectrum.Verified := ⟨spec85, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec86 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 2), (3, 5), (3, 6), (5, 7), (7, 6)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 277), (9, 550), (10, 1112), (11, 2155)], [2155, 1112, 3123, 550, 2637, 3605, 277, 2430, 1357, 3366, 819, 2904, 1899, 3840, 139, 2272, 1235, 3256, 685, 2758, 1781, 3742, 414, 1478, 3501, 952, 3027, 2016]⟩
def shape86 : Spectrum.Verified := ⟨spec86, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec87 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 7), (4, 2), (5, 3), (5, 7), (6, 3), (6, 7)]⟩, [178, 68, 8, 144, 32, 64, 128],
  [(7, 139), (8, 277), (9, 600), (10, 1062), (11, 2155)], [2155, 1062, 3149, 600, 2611, 3605, 277, 2430, 1331, 3416, 845, 2854, 1899, 3840, 139, 2272, 1197, 3270, 723, 2744, 1781, 3742, 414, 1464, 3539, 966, 2989, 2016]⟩
def shape87 : Spectrum.Verified := ⟨spec87, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
