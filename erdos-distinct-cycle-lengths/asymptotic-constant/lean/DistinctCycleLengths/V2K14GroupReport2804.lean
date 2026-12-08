module
public import DistinctCycleLengths.V2K14GroupEvidence2804
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2804
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1106,1138),1⟩,⟨(1112,1116),1⟩,⟨(1120,1124),2⟩,⟨(1383,1400),1⟩,⟨(1400,1405),2⟩,⟨(1448,1453),2⟩,⟨(1664,1680),1⟩,⟨(1680,1686),2⟩,⟨(1680,1702),1⟩,⟨(1945,1960),1⟩,⟨(1949,1978),1⟩,⟨(1955,1956),1⟩,⟨(1960,1967),1⟩,⟨(1961,1982),2⟩,⟨(2008,2015),2⟩,⟨(2214,2236),1⟩,⟨(2226,2240),1⟩,⟨(2230,2258),1⟩,⟨(2240,2248),3⟩,⟨(2274,2288),3⟩,⟨(2288,2296),3⟩,⟨(2495,2516),1⟩,⟨(2501,2542),1⟩,⟨(2507,2520),4⟩,⟨(2511,2538),2⟩,⟨(2516,2517),1⟩,⟨(2520,2529),9⟩,⟨(2523,2542),2⟩,⟨(2568,2577),2⟩,⟨(2776,2796),1⟩,⟨(2782,2822),1⟩,⟨(2788,2800),9⟩,⟨(2792,2818),1⟩,⟨(2800,2810),6⟩,⟨(2804,2822),2⟩,⟨(2836,2848),4⟩,⟨(2848,2858),6⟩,⟨(2852,2870),2⟩,⟨(3051,3098),3⟩,⟨(3057,3076),2⟩,⟨(3063,3102),7⟩,⟨(3069,3080),12⟩,⟨(3073,3098),7⟩,⟨(3076,3079),6⟩,⟨(3080,3091),18⟩,⟨(3085,3102),5⟩,⟨(3111,3150),1⟩,⟨(3117,3128),7⟩,⟨(3121,3146),1⟩,⟨(3128,3139),3⟩,⟨(3133,3150),3⟩,⟨(3332,3378),2⟩,⟨(3338,3356),1⟩,⟨(3344,3382),3⟩,⟨(3350,3360),7⟩,⟨(3354,3378),8⟩,⟨(3356,3360),9⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3360,3372),19⟩,⟨(3366,3382),17⟩,⟨(3380,3426),1⟩,⟨(3392,3430),2⟩,⟨(3398,3408),7⟩,⟨(3402,3426),5⟩,⟨(3404,3408),3⟩,⟨(3408,3420),18⟩,⟨(3414,3430),1⟩,⟨(3613,3658),5⟩,⟨(3619,3636),7⟩,⟨(3625,3662),6⟩,⟨(3631,3640),12⟩,⟨(3635,3658),5⟩,⟨(3636,3641),11⟩,⟨(3640,3653),15⟩,⟨(3647,3662),9⟩,⟨(3661,3706),3⟩,⟨(3667,3684),2⟩,⟨(3673,3710),2⟩,⟨(3679,3688),14⟩,⟨(3683,3706),5⟩,⟨(3684,3689),9⟩,⟨(3688,3701),16⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3695,3710),11⟩,⟨(3894,3938),9⟩,⟨(3900,3916),5⟩,⟨(3906,3942),13⟩,⟨(3912,3920),20⟩,⟨(3916,3922),20⟩,⟨(3916,3938),16⟩,⟨(3920,3934),24⟩,⟨(3928,3942),14⟩,⟨(3942,3986),3⟩,⟨(3948,3964),5⟩,⟨(3954,3990),6⟩,⟨(3960,3968),14⟩,⟨(3964,3970),13⟩,⟨(3964,3986),7⟩,⟨(3968,3982),14⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3976,3990),9⟩,⟨(4175,4218),15⟩,⟨(4181,4196),7⟩,⟨(4187,4222),8⟩,⟨(4193,4200),22⟩,⟨(4196,4203),12⟩,⟨(4197,4218),10⟩,⟨(4200,4215),17⟩,⟨(4209,4222),14⟩,⟨(4223,4266),7⟩,⟨(4229,4244),7⟩,⟨(4235,4270),9⟩,⟨(4241,4248),21⟩,⟨(4244,4251),16⟩,⟨(4245,4266),18⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4248,4263),23⟩,⟨(4257,4270),15⟩,⟨(4456,4498),19⟩,⟨(4462,4476),20⟩,⟨(4468,4502),22⟩,⟨(4474,4480),19⟩,⟨(4476,4484),14⟩,⟨(4478,4498),15⟩,⟨(4480,4496),18⟩,⟨(4490,4502),13⟩,⟨(4504,4546),11⟩,⟨(4510,4524),10⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4516,4550),11⟩,⟨(4522,4528),18⟩,⟨(4524,4532),12⟩,⟨(4526,4546),7⟩,⟨(4528,4544),12⟩,⟨(4538,4550),15⟩,⟨(4737,4778),17⟩,⟨(4743,4756),16⟩,⟨(4749,4782),16⟩,⟨(4755,4760),15⟩,⟨(4756,4765),16⟩,⟨(4759,4778),17⟩,⟨(4760,4777),13⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4771,4782),25⟩,⟨(4785,4826),20⟩,⟨(4791,4804),15⟩,⟨(4797,4830),22⟩,⟨(4803,4808),17⟩,⟨(4804,4813),20⟩,⟨(4807,4826),13⟩,⟨(4808,4825),17⟩,⟨(4819,4830),16⟩,⟨(5018,5058),13⟩,⟨(5024,5036),18⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(5030,5062),14⟩,⟨(5036,5040),12⟩,⟨(5036,5046),14⟩,⟨(5040,5058),25⟩,⟨(5052,5062),10⟩,⟨(5066,5106),23⟩,⟨(5072,5084),13⟩,⟨(5078,5110),17⟩,⟨(5084,5088),21⟩,⟨(5084,5094),12⟩,⟨(5088,5106),22⟩,⟨(5100,5110),15⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5299,5338),9⟩,⟨(5305,5316),12⟩,⟨(5311,5342),18⟩,⟨(5316,5327),11⟩,⟨(5317,5320),6⟩,⟨(5320,5339),7⟩,⟨(5321,5338),14⟩,⟨(5333,5342),9⟩,⟨(5347,5386),14⟩,⟨(5353,5364),20⟩,⟨(5359,5390),19⟩,⟨(5364,5375),15⟩,⟨(5365,5368),13⟩,⟨(5368,5387),10⟩,⟨(5369,5386),13⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(5381,5390),12⟩,⟨(5580,5618),7⟩,⟨(5586,5596),4⟩,⟨(5592,5622),5⟩,⟨(5596,5608),6⟩,⟨(5598,5600),3⟩,⟨(5600,5620),1⟩,⟨(5602,5618),7⟩,⟨(5614,5622),10⟩,⟨(5628,5666),10⟩,⟨(5634,5644),17⟩,⟨(5640,5670),17⟩,⟨(5644,5656),5⟩,⟨(5646,5648),4⟩,⟨(5648,5668),1⟩,⟨(5650,5666),12⟩,⟨(5662,5670),8⟩,⟨(5861,5898),6⟩,⟨(5867,5876),6⟩,⟨(5873,5902),4⟩,⟨(5876,5889),3⟩,⟨(5879,5880),2⟩,⟨(5883,5898),1⟩,⟨(5895,5902),1⟩,⟨(5909,5946),8⟩,⟨(5915,5924),5⟩,⟨(5921,5950),4⟩,⟨(5924,5937),7⟩,⟨(5927,5928),1⟩,⟨(5928,5949),1⟩,⟨(5931,5946),6⟩,⟨(5943,5950),3⟩,⟨(6142,6178),2⟩,⟨(6148,6156),2⟩,⟨(6154,6182),3⟩,⟨(6176,6182),1⟩,⟨(6190,6226),1⟩,⟨(6196,6204),2⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(6202,6230),4⟩,⟨(6212,6226),1⟩,⟨(6224,6230),2⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10]
theorem source_report : report = MovingHistogram.lookup 2848 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2848 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2804
