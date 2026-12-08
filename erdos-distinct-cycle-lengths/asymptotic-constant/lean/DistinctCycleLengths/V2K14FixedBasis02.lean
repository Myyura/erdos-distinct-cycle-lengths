module
public import DistinctCycleLengths.V2RawBasis

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum

open RawBasis

def data8 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (4, 8), (10, 12), (10, 11), (12, 13), (6, 9), (5, 7), (8, 13), (11, 9)],
  [3122, 12484, 776, 1040, 2080, 4160, 8320, 256, 512, 1024, 2048, 4096, 8192], [(13, 8333), (14, 18987), (15, 34328), (16, 71776), (17, 131366), (18, 262227), (19, 528582), (20, 1049877)]⟩
theorem valid8 : data8.checked = true := by decide +kernel
theorem unique8 : (data8.basis.map Prod.fst).Nodup := by decide +kernel

def data9 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (6, 11), (6, 12), (8, 13), (8, 12), (10, 13), (10, 5), (7, 11), (7, 5), (9, 12), (9, 4), (13, 11)],
  [1074, 6340, 8968, 1040, 32, 6208, 128, 8448, 512, 1024, 2048, 4096, 8192], [(13, 10406), (14, 21133), (15, 33304), (16, 66656), (17, 131155), (18, 264486), (19, 524557), (20, 1053862)]⟩
theorem valid9 : data9.checked = true := by decide +kernel
theorem unique9 : (data9.basis.map Prod.fst).Nodup := by decide +kernel

def data10 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 10), (6, 11), (6, 12), (8, 13), (10, 11), (10, 5), (8, 12), (9, 13), (9, 5), (7, 12), (7, 4), (11, 13)],
  [1074, 6340, 8968, 1040, 32, 6208, 128, 8448, 512, 1024, 2048, 4096, 8192], [(13, 9771), (14, 16920), (15, 34982), (16, 70016), (17, 131349), (18, 264288), (19, 524363), (20, 1053862)]⟩
theorem valid10 : data10.checked = true := by decide +kernel
theorem unique10 : (data10.basis.map Prod.fst).Nodup := by decide +kernel

def data11 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (5, 10), (5, 11), (6, 12), (7, 13), (4, 8), (4, 7), (6, 10), (12, 11), (12, 8), (13, 9), (13, 11), (9, 10)],
  [3122, 12484, 776, 16, 3104, 4160, 8320, 256, 512, 1024, 2048, 4096, 8192], [(13, 8333), (14, 16459), (15, 33331), (16, 68659), (17, 133286), (18, 266566), (19, 529491), (20, 1049365)]⟩
theorem valid11 : data11.checked = true := by decide +kernel
theorem unique11 : (data11.basis.map Prod.fst).Nodup := by decide +kernel


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum
