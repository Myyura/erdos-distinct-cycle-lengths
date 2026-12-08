module
public import DistinctCycleLengths.V2RawBasis

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum

open RawBasis

def data4 : Shape := ⟨11, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (5, 11), (4, 8), (10, 6), (10, 11), (6, 9), (7, 8), (7, 11), (9, 5)],
  [3122, 196, 776, 1040, 2080, 64, 128, 256, 512, 1024, 2048], [(11, 2189), (12, 4651), (13, 9752), (14, 16678), (15, 32966), (16, 66643), (17, 131349)]⟩
theorem valid4 : data4.checked = true := by decide +kernel
theorem unique4 : (data4.basis.map Prod.fst).Nodup := by decide +kernel

def data5 : Shape := ⟨11, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (5, 11), (4, 9), (6, 5), (6, 10), (11, 8), (11, 7), (10, 8), (9, 7)],
  [3122, 196, 776, 1040, 2080, 64, 128, 256, 512, 1024, 2048], [(11, 2317), (12, 4147), (13, 8747), (14, 17557), (15, 33875), (16, 66189), (17, 131398)]⟩
theorem valid5 : data5.checked = true := by decide +kernel
theorem unique5 : (data5.basis.map Prod.fst).Nodup := by decide +kernel

def data6 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (4, 11), (5, 12), (5, 13), (8, 10), (6, 10), (8, 12), (7, 12), (6, 13), (9, 13), (7, 11), (9, 11)],
  [15410, 196, 776, 3088, 12320, 64, 128, 256, 512, 1024, 2048, 4096, 8192], [(13, 8845), (14, 16939), (15, 34965), (16, 67667), (17, 135219), (18, 266517), (19, 525387), (20, 1049869)]⟩
theorem valid6 : data6.checked = true := by decide +kernel
theorem unique6 : (data6.basis.map Prod.fst).Nodup := by decide +kernel

def data7 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (4, 11), (6, 12), (7, 13), (6, 11), (8, 11), (9, 12), (10, 12), (8, 13), (10, 13), (9, 5), (7, 5)],
  [3122, 12484, 776, 3088, 32, 4160, 8320, 256, 512, 1024, 2048, 4096, 8192], [(13, 9259), (14, 17549), (15, 35110), (16, 68139), (17, 135366), (18, 266827), (19, 524565), (20, 1048659)]⟩
theorem valid7 : data7.checked = true := by decide +kernel
theorem unique7 : (data7.basis.map Prod.fst).Nodup := by decide +kernel


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum
