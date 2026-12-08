module
public import DistinctCycleLengths.V2K14GroupEvidence2809
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2809
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1086,1104),1⟩,⟨(1128,1142),2⟩,⟨(1130,1178),1⟩,⟨(1688,1696),17⟩,⟨(2172,2208),1⟩,⟨(2214,2246),3⟩,⟨(2234,2264),13⟩,⟨(2256,2284),2⟩,⟨(2260,2356),1⟩,⟨(2272,2306),3⟩,⟨(2782,2792),32⟩,⟨(2818,2874),32⟩,⟨(2824,2830),30⟩,⟨(3258,3312),1⟩,⟨(3300,3350),4⟩,⟨(3338,3350),1⟩,⟨(3342,3388),3⟩,⟨(3364,3442),1⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3376,3392),124⟩,⟨(3390,3534),1⟩,⟨(3402,3484),4⟩,⟨(3414,3434),3⟩,⟨(3868,3896),37⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3910,3934),113⟩,⟨(3922,3960),82⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3948,4052),37⟩,⟨(3952,3972),9⟩,⟨(3960,4002),113⟩,⟨(4386,4454),11⟩,⟨(4428,4492),22⟩,⟨(4436,4442),3⟩,⟨(4470,4530),1⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4478,4480),239⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4494,4620),3⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4506,4570),239⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4518,4520),210⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(4532,4662),11⟩,⟨(4544,4612),22⟩,⟨(4556,4562),1⟩,⟨(4954,5000),10⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(4996,5038),163⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(5026,5046),48⟩,⟨(5038,5076),86⟩,⟨(5052,5138),48⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(5064,5088),470⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5078,5230),10⟩,⟨(5090,5180),163⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5102,5130),86⟩,⟨(5514,5596),11⟩,⟨(5522,5546),2⟩,⟨(5556,5634),4⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5564,5584),108⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5606,5622),255⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5610,5656),198⟩,⟨(5624,5798),2⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5636,5748),108⟩,⟨(5648,5660),64⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5648,5698),255⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(5674,5790),11⟩,⟨(5686,5740),4⟩,⟨(6082,6142),14⟩,⟨(6124,6180),50⟩,⟨(6130,6132),26⟩,⟨(6156,6224),12⟩,⟨(6166,6218),18⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(6168,6174),74⟩,⟨(6182,6316),26⟩,⟨(6194,6266),74⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def reported21 : List SlotGroup := [⟨(6206,6216),104⟩,⟨(6220,6358),14⟩,⟨(6232,6308),50⟩,⟨(6244,6258),18⟩,⟨(6642,6738),1⟩,⟨(6650,6688),4⟩,⟨(6684,6776),1⟩,⟨(6692,6726),4⟩,⟨(6714,6742),2⟩]
theorem partReport21 : part21.map reportedSlots = reported21 := by decide +kernel
def reported22 : List SlotGroup := [⟨(6734,6764),9⟩,⟨(6740,6834),2⟩,⟨(6752,6784),4⟩,⟨(6766,6926),4⟩,⟨(6776,6802),10⟩,⟨(6778,6876),4⟩,⟨(6790,6826),9⟩,⟨(6816,6918),1⟩,⟨(6828,6868),1⟩]
theorem partReport22 : part22.map reportedSlots = reported22 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20 ++ reported21 ++ reported22
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20,partReport21,partReport22]
theorem source_report : report = MovingHistogram.lookup 2853 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2853 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2809
