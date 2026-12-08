module
public import DistinctCycleLengths.V2K14GroupEvidence2795
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2795
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1098,1120),1⟩,⟨(1112,1214),3⟩,⟨(1116,1172),1⟩,⟨(1702,1714),14⟩,⟨(2196,2240),1⟩,⟨(2214,2292),7⟩,⟨(2232,2312),5⟩,⟨(2232,2344),1⟩,⟨(2284,2330),5⟩,⟨(2812,2822),37⟩,⟨(2814,2928),20⟩,⟨(2830,2874),37⟩,⟨(3294,3360),1⟩,⟨(3312,3412),5⟩,⟨(3330,3464),5⟩,⟨(3336,3642),1⟩,⟨(3344,3526),5⟩,⟨(3348,3516),1⟩,⟨(3352,3410),6⟩,⟨(3396,3544),5⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3404,3428),146⟩,⟨(3446,3456),6⟩,⟨(3910,3942),36⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3926,4142),14⟩,⟨(3928,3994),128⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3934,4026),86⟩,⟨(3946,4046),36⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(3986,4044),86⟩,⟨(4410,4532),5⟩,⟨(4428,4584),9⟩,⟨(4446,4636),5⟩,⟨(4456,4740),1⟩,⟨(4464,4624),4⟩,⟨(4472,4508),5⟩,⟨(4508,4758),1⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4516,4642),129⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4524,4526),286⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4544,4576),286⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(4562,4628),5⟩,⟨(4568,4660),4⟩,⟨(5008,5062),9⟩,⟨(5026,5114),98⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(5044,5166),98⟩,⟨(5046,5240),28⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(5054,5124),99⟩,⟨(5062,5218),9⟩,⟨(5098,5258),28⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(5106,5142),550⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5158,5160),99⟩,⟨(5508,5652),2⟩,⟨(5526,5704),6⟩,⟨(5544,5756),6⟩,⟨(5562,5808),2⟩,⟨(5584,5722),2⟩,⟨(5592,5606),1⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5624,5644),92⟩,⟨(5628,5856),6⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5636,5740),246⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5642,5696),228⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5660,5748),92⟩,⟨(5678,5800),1⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5688,5758),246⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5740,5776),2⟩,⟨(6124,6234),24⟩,⟨(6142,6286),36⟩,⟨(6160,6338),24⟩,⟨(6166,6338),21⟩,⟨(6174,6222),21⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(6218,6356),92⟩,⟨(6226,6240),88⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(6258,6278),88⟩,⟨(6270,6374),21⟩,⟨(6276,6330),21⟩,⟨(6624,6824),2⟩,⟨(6660,6928),2⟩,⟨(6722,6764),2⟩,⟨(6740,6816),8⟩,⟨(6748,6954),4⟩,⟨(6756,6838),5⟩,⟨(6758,6868),8⟩,⟨(6776,6920),2⟩,⟨(6800,6972),4⟩,⟨(6808,6856),10⟩,⟨(6860,6874),5⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20]
theorem source_report : report = MovingHistogram.lookup 2839 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2839 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2795
