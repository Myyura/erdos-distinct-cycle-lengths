module
public import DistinctCycleLengths.V2MaskCertificate

/-! Four or fewer edge-labelled topologies from the moving affine data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.Spectra
open V2MaskGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def spec48 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (6, 5), (3, 4), (3, 7), (4, 6), (5, 7)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 179), (8, 269), (9, 582), (10, 1067), (11, 2131)], [2131, 1067, 3192, 582, 2581, 1645, 3646, 269, 2398, 1318, 3445, 843, 2840, 1888, 3891, 179, 2272, 1176, 3275, 757, 2726, 3725, 446, 1429, 3526, 1016, 2987, 2003, 3968]⟩
def shape48 : Spectrum.Verified := ⟨spec48, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec49 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (6, 5), (3, 4), (3, 7), (4, 6), (7, 5)]⟩, [50, 196, 8, 16, 32, 64, 128],
  [(7, 179), (8, 269), (9, 582), (10, 1067), (11, 2131)], [2131, 1067, 3192, 582, 2581, 1645, 3646, 269, 2398, 1318, 3445, 843, 2840, 1888, 3891, 179, 2272, 1176, 3275, 757, 2726, 3725, 446, 1429, 3526, 1016, 2987, 2003, 3968]⟩
def shape49 : Spectrum.Verified := ⟨spec49, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec50 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (2, 4), (4, 7), (3, 5), (7, 6), (5, 6)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 333), (9, 533), (10, 1126), (11, 2099)], [2099, 1126, 3157, 533, 2598, 1651, 3648, 333, 2430, 1323, 3352, 856, 2923, 1854, 3853, 139, 2232, 1261, 3294, 670, 2733, 1784, 454, 2549, 1440, 3475, 979, 3040, 3974]⟩
def shape50 : Spectrum.Verified := ⟨spec50, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

def spec51 : Spectrum := ⟨⟨7, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (2, 4), (4, 7), (6, 7), (6, 5), (5, 3)]⟩, [50, 68, 136, 16, 32, 64, 128],
  [(7, 139), (8, 333), (9, 614), (10, 1075), (11, 2069)], [2069, 1075, 3110, 614, 2675, 1621, 3648, 333, 2392, 1406, 3435, 811, 2878, 1816, 3853, 139, 2206, 1208, 3245, 749, 2808, 1758, 454, 2515, 1525, 3552, 928, 1939, 3974]⟩
def shape51 : Spectrum.Verified := ⟨spec51, by decide +kernel,
  by decide +kernel, by decide +kernel⟩

end DistinctCycleLengths.V2K14Moving.Spectra
