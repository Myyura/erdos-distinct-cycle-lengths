module
public import DistinctCycleLengths.V2K14GroupEvidence2867
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2867
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1120,1122),3⟩,⟨(1126,1129),1⟩,⟨(1140,1142),2⟩,⟨(1632,1637),2⟩,⟨(1656,1660),2⟩,⟨(1662,1667),1⟩,⟨(1676,1680),1⟩,⟨(1682,1687),1⟩,⟨(1696,1700),2⟩,⟨(1710,1713),1⟩,⟨(2192,2198),1⟩,⟨(2198,2205),1⟩,⟨(2212,2218),1⟩,⟨(2216,2221),12⟩,⟨(2232,2238),1⟩,⟨(2240,2244),1⟩,⟨(2246,2251),2⟩,⟨(2252,2258),2⟩,⟨(2260,2264),1⟩,⟨(2266,2271),10⟩,⟨(2280,2284),2⟩,⟨(2734,2743),1⟩,⟨(2744,2753),2⟩,⟨(2748,2756),1⟩,⟨(2758,2766),8⟩,⟨(2768,2776),1⟩,⟨(2772,2779),8⟩,⟨(2774,2783),1⟩,⟨(2776,2782),2⟩,⟨(2782,2789),2⟩,⟨(2796,2802),1⟩,⟨(2800,2805),2⟩,⟨(2802,2809),8⟩,⟨(2816,2822),10⟩,⟨(2822,2829),1⟩,⟨(2830,2835),1⟩,⟨(2836,2842),2⟩,⟨(2850,2855),1⟩,⟨(3270,3281),1⟩,⟨(3284,3294),1⟩,⟨(3300,3311),2⟩,⟨(3304,3314),1⟩,⟨(3310,3321),1⟩,⟨(3312,3320),3⟩,⟨(3314,3324),26⟩,⟨(3318,3327),2⟩,⟨(3328,3337),38⟩,⟨(3332,3340),1⟩,⟨(3338,3347),8⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3342,3350),16⟩,⟨(3352,3360),12⟩,⟨(3356,3363),8⟩,⟨(3358,3367),2⟩,⟨(3364,3374),1⟩,⟨(3366,3373),1⟩,⟨(3372,3380),9⟩,⟨(3386,3393),8⟩,⟨(3400,3406),1⟩,⟨(3406,3413),1⟩,⟨(3420,3426),1⟩,⟨(3840,3852),1⟩,⟨(3846,3859),1⟩,⟨(3854,3865),2⟩,⟨(3868,3878),1⟩,⟨(3870,3882),10⟩,⟨(3874,3885),8⟩,⟨(3884,3895),30⟩,⟨(3888,3898),14⟩,⟨(3894,3905),2⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3898,3908),110⟩,⟨(3902,3911),1⟩,⟨(3908,3918),11⟩,⟨(3912,3921),62⟩,⟨(3922,3931),16⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3926,3934),8⟩,⟨(3936,3944),3⟩,⟨(3942,3951),1⟩,⟨(3956,3964),1⟩,⟨(4362,4377),1⟩,⟨(4382,4397),1⟩,⟨(4410,4423),8⟩,⟨(4412,4427),2⟩,⟨(4424,4436),16⟩,⟨(4430,4443),2⟩,⟨(4438,4449),1⟩,⟨(4444,4456),13⟩,⟨(4454,4466),30⟩,⟨(4458,4469),24⟩,⟨(4464,4476),1⟩,⟨(4468,4479),56⟩,⟨(4472,4482),5⟩,⟨(4478,4489),1⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4482,4492),70⟩,⟨(4492,4502),3⟩,⟨(4496,4505),26⟩,⟨(4918,4935),1⟩,⟨(4946,4961),1⟩,⟨(4966,4981),2⟩,⟨(4980,4994),15⟩,⟨(4994,5007),32⟩,⟨(4996,5011),12⟩,⟨(5000,5014),2⟩,⟨(5008,5020),7⟩,⟨(5014,5027),1⟩,⟨(5028,5040),5⟩,⟨(5038,5050),22⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(5052,5063),38⟩,⟨(5066,5076),18⟩,⟨(5460,5480),1⟩,⟨(5502,5519),1⟩,⟨(5516,5532),1⟩,⟨(5536,5552),3⟩,⟨(5550,5565),1⟩,⟨(5564,5578),7⟩,⟨(5580,5595),2⟩,⟨(5622,5634),2⟩,⟨(5636,5647),2⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5]
theorem source_report : report = MovingHistogram.lookup 2911 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2911 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2867
