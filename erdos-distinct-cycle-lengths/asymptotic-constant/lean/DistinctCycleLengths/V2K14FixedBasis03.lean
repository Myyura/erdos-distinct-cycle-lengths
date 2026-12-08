module
public import DistinctCycleLengths.V2RawBasis

@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.AffineSpectrum

open RawBasis

def data12 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (5, 10), (6, 11), (7, 12), (7, 13), (10, 11), (6, 4), (8, 4), (9, 12), (11, 12), (10, 13), (8, 13), (9, 5)],
  [1074, 14532, 776, 16, 1056, 2112, 12416, 256, 512, 1024, 2048, 4096, 8192], [(13, 9779), (14, 16427), (15, 32909), (16, 67910), (17, 134240), (18, 266835), (19, 528582), (20, 1048853)]⟩
theorem valid12 : data12.checked = true := by decide +kernel
theorem unique12 : (data12.basis.map Prod.fst).Nodup := by decide +kernel

def data13 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (4, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 9), (8, 12), (6, 9), (13, 12), (13, 10), (7, 11), (3, 5), (11, 10)],
  [3634, 12484, 264, 1552, 2080, 4160, 8320, 256, 512, 1024, 2048, 4096, 8192], [(13, 8589), (14, 18598), (15, 33067), (16, 71776), (17, 135755), (18, 263251), (19, 524309), (20, 1050136)]⟩
theorem valid13 : data13.checked = true := by decide +kernel
theorem unique13 : (data13.basis.map Prod.fst).Nodup := by decide +kernel

def data14 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (4, 9), (4, 10), (5, 11), (7, 12), (8, 13), (9, 12), (13, 10), (9, 6), (7, 8), (3, 5), (12, 13), (11, 10), (11, 6)],
  [3634, 4292, 8456, 1552, 2080, 64, 4224, 8448, 512, 1024, 2048, 4096, 8192], [(13, 10571), (14, 21133), (15, 33067), (16, 65734), (17, 131093), (18, 268486), (19, 525848), (20, 1049651)]⟩
theorem valid14 : data14.checked = true := by decide +kernel
theorem unique14 : (data14.basis.map Prod.fst).Nodup := by decide +kernel

def data15 : Shape := ⟨13, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (4, 9), (5, 10), (5, 11), (6, 12), (7, 13), (6, 9), (8, 11), (7, 3), (8, 4), (10, 13), (9, 13), (10, 12), (11, 12)],
  [3634, 12484, 264, 528, 3104, 4160, 8320, 256, 512, 1024, 2048, 4096, 8192], [(13, 8491), (14, 17557), (15, 32838), (16, 65677), (17, 135763), (18, 266571), (19, 526899), (20, 1051699)]⟩
theorem valid15 : data15.checked = true := by decide +kernel
theorem unique15 : (data15.basis.map Prod.fst).Nodup := by decide +kernel


end DistinctCycleLengths.V2K14Fixed.AffineSpectrum
