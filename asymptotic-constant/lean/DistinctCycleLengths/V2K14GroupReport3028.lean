module
public import DistinctCycleLengths.V2K14GroupEvidence3028
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3028
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1094,1148),1⟩,⟨(1108,1139),2⟩,⟨(1110,1150),1⟩,⟨(1111,1127),3⟩,⟨(1641,1722),1⟩,⟨(1661,1703),1⟩,⟨(1663,1714),2⟩,⟨(1669,1703),3⟩,⟨(1675,1680),2⟩,⟨(1682,1686),4⟩,⟨(2188,2296),2⟩,⟨(2212,2256),2⟩,⟨(2214,2267),2⟩,⟨(2216,2278),1⟩,⟨(2222,2254),2⟩,⟨(2233,2256),3⟩,⟨(2235,2250),1⟩,⟨(2237,2261),9⟩,⟨(2239,2272),2⟩,⟨(2244,2258),2⟩,⟨(2765,2820),1⟩,⟨(2769,2828),1⟩,⟨(2771,2853),1⟩,⟨(2780,2830),4⟩,⟨(2788,2814),7⟩,⟨(2790,2825),11⟩,⟨(2791,2832),1⟩,⟨(2792,2836),7⟩,⟨(2797,2809),11⟩,⟨(2808,2811),13⟩,⟨(2813,2819),4⟩,⟨(3322,3406),1⟩,⟨(3324,3417),3⟩,⟨(3327,3404),3⟩,⟨(3328,3439),3⟩,⟨(3333,3381),2⟩,⟨(3338,3406),2⟩,⟨(3341,3378),7⟩,⟨(3343,3389),12⟩,⟨(3344,3383),13⟩,⟨(3345,3400),23⟩,⟨(3347,3411),6⟩,⟨(3349,3422),3⟩,⟨(3355,3385),9⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3361,3362),9⟩,⟨(3364,3372),25⟩,⟨(3366,3383),23⟩,⟨(3366,3387),2⟩,⟨(3874,3978),2⟩,⟨(3875,3970),1⟩,⟨(3879,3992),5⟩,⟨(3880,3955),2⟩,⟨(3891,3957),11⟩,⟨(3894,3942),2⟩,⟨(3896,3953),26⟩,⟨(3897,3934),2⟩,⟨(3898,3964),22⟩,⟨(3900,3975),12⟩,⟨(3902,3959),14⟩,⟨(3902,3986),6⟩,⟨(3908,3936),17⟩,⟨(3913,3914),1⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3915,3925),20⟩,⟨(3917,3936),53⟩,⟨(3919,3938),63⟩,⟨(3919,3947),47⟩,⟨(3921,3958),15⟩,⟨(3923,3969),1⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3930,3940),20⟩,⟨(3941,3942),1⟩,⟨(4427,4529),1⟩,⟨(4430,4545),4⟩,⟨(4434,4567),1⟩,⟨(4438,4531),8⟩,⟨(4438,4589),2⟩,⟨(4447,4506),1⟩,⟨(4449,4517),9⟩,⟨(4449,4533),5⟩,⟨(4451,4528),22⟩,⟨(4453,4539),24⟩,⟨(4455,4510),27⟩,⟨(4455,4550),15⟩,⟨(4457,4561),4⟩,⟨(4460,4535),1⟩,⟨(4461,4487),1⟩,⟨(4466,4478),1⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4466,4512),61⟩,⟨(4468,4489),16⟩,⟨(4470,4500),102⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4472,4489),40⟩,⟨(4472,4511),92⟩,⟨(4474,4522),54⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4476,4533),17⟩,⟨(4477,4514),30⟩,⟨(4478,4544),3⟩,⟨(4483,4491),119⟩,⟨(4488,4516),1⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4493,4494),110⟩,⟨(4495,4505),25⟩,⟨(4497,4516),1⟩,⟨(4974,5103),1⟩,⟨(4981,5098),1⟩,⟨(4985,5105),1⟩,⟨(4985,5120),1⟩,⟨(4989,5142),4⟩,⟨(4991,5082),1⟩,⟨(4996,5107),2⟩,⟨(5002,5081),19⟩,⟨(5002,5084),21⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(5004,5092),27⟩,⟨(5006,5103),27⟩,⟨(5008,5061),2⟩,⟨(5008,5114),18⟩,⟨(5010,5125),5⟩,⟨(5012,5136),4⟩,⟨(5013,5086),43⟩,⟨(5014,5147),2⟩,⟨(5019,5042),1⟩,⟨(5019,5063),36⟩,⟨(5021,5053),15⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(5023,5064),75⟩,⟨(5024,5088),16⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(5025,5075),123⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(5027,5086),96⟩,⟨(5029,5097),59⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5030,5065),115⟩,⟨(5031,5108),8⟩,⟨(5036,5042),30⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5041,5067),114⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5044,5047),143⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5046,5058),170⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5048,5069),90⟩,⟨(5050,5080),25⟩,⟨(5052,5069),22⟩,⟨(5052,5091),1⟩,⟨(5063,5071),2⟩,⟨(5532,5679),1⟩,⟨(5536,5673),1⟩,⟨(5540,5695),4⟩,⟨(5549,5658),17⟩,⟨(5555,5635),1⟩,⟨(5555,5645),3⟩,⟨(5557,5656),19⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5559,5667),19⟩,⟨(5560,5660),26⟩,⟨(5561,5678),20⟩,⟨(5563,5689),14⟩,⟨(5565,5700),13⟩,⟨(5566,5637),18⟩,⟨(5567,5711),3⟩,⟨(5569,5722),2⟩,⟨(5571,5662),6⟩,⟨(5572,5614),1⟩,⟨(5574,5617),6⟩,⟨(5576,5628),48⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5577,5639),85⟩,⟨(5578,5639),96⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(5580,5650),81⟩,⟨(5582,5661),62⟩,⟨(5583,5616),23⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(5584,5672),37⟩,⟨(5586,5683),16⟩,⟨(5588,5641),76⟩,⟨(5589,5593),2⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def reported21 : List SlotGroup := [⟨(5594,5618),116⟩,⟨(5595,5600),15⟩]
theorem partReport21 : part21.map reportedSlots = reported21 := by decide +kernel
def reported22 : List SlotGroup := [⟨(5597,5611),86⟩]
theorem partReport22 : part22.map reportedSlots = reported22 := by decide +kernel
def reported23 : List SlotGroup := [⟨(5599,5622),148⟩,⟨(5599,5643),27⟩]
theorem partReport23 : part23.map reportedSlots = reported23 := by decide +kernel
def reported24 : List SlotGroup := [⟨(5601,5633),116⟩,⟨(5603,5644),72⟩]
theorem partReport24 : part24.map reportedSlots = reported24 := by decide +kernel
def reported25 : List SlotGroup := [⟨(5605,5620),153⟩,⟨(5605,5655),19⟩,⟨(5607,5666),3⟩]
theorem partReport25 : part25.map reportedSlots = reported25 := by decide +kernel
def reported26 : List SlotGroup := [⟨(5616,5622),98⟩,⟨(5624,5627),16⟩,⟨(6091,6248),1⟩,⟨(6096,6232),11⟩,⟨(6101,6303),1⟩,⟨(6105,6325),1⟩,⟨(6107,6234),8⟩,⟨(6108,6209),3⟩,⟨(6110,6220),8⟩,⟨(6112,6231),8⟩,⟨(6113,6211),8⟩,⟨(6114,6242),9⟩,⟨(6116,6253),6⟩,⟨(6118,6236),1⟩,⟨(6118,6264),6⟩,⟨(6119,6188),1⟩,⟨(6120,6275),8⟩,⟨(6122,6286),5⟩]
theorem partReport26 : part26.map reportedSlots = reported26 := by decide +kernel
def reported27 : List SlotGroup := [⟨(6124,6213),42⟩,⟨(6127,6181),3⟩,⟨(6129,6192),18⟩,⟨(6130,6190),10⟩,⟨(6131,6203),48⟩,⟨(6133,6214),50⟩]
theorem partReport27 : part27.map reportedSlots = reported27 := by decide +kernel
def reported28 : List SlotGroup := [⟨(6135,6215),34⟩,⟨(6135,6225),35⟩,⟨(6137,6236),25⟩,⟨(6139,6247),17⟩,⟨(6141,6192),53⟩,⟨(6141,6258),11⟩,⟨(6143,6269),1⟩,⟨(6146,6217),6⟩,⟨(6147,6169),12⟩]
theorem partReport28 : part28.map reportedSlots = reported28 := by decide +kernel
def reported29 : List SlotGroup := [⟨(6148,6164),12⟩,⟨(6150,6175),39⟩,⟨(6152,6186),82⟩]
theorem partReport29 : part29.map reportedSlots = reported29 := by decide +kernel
def reported30 : List SlotGroup := [⟨(6152,6194),93⟩,⟨(6154,6197),85⟩]
theorem partReport30 : part30.map reportedSlots = reported30 := by decide +kernel
def reported31 : List SlotGroup := [⟨(6156,6208),63⟩,⟨(6158,6171),51⟩,⟨(6158,6219),41⟩,⟨(6160,6230),3⟩]
theorem partReport31 : part31.map reportedSlots = reported31 := by decide +kernel
def reported32 : List SlotGroup := [⟨(6163,6196),59⟩,⟨(6169,6173),100⟩,⟨(6174,6198),15⟩]
theorem partReport32 : part32.map reportedSlots = reported32 := by decide +kernel
def reported33 : List SlotGroup := [⟨(6175,6180),93⟩,⟨(6177,6191),42⟩,⟨(6179,6202),14⟩,⟨(6643,6806),2⟩,⟨(6654,6808),1⟩,⟨(6656,6878),2⟩,⟨(6660,6785),4⟩,⟨(6663,6784),1⟩,⟨(6665,6795),2⟩,⟨(6667,6806),1⟩,⟨(6669,6817),4⟩,⟨(6671,6787),15⟩,⟨(6671,6828),2⟩,⟨(6673,6839),3⟩,⟨(6677,6764),2⟩,⟨(6677,6861),1⟩,⟨(6680,6745),2⟩,⟨(6682,6756),7⟩]
theorem partReport33 : part33.map reportedSlots = reported33 := by decide +kernel
def reported34 : List SlotGroup := [⟨(6682,6789),6⟩,⟨(6683,6741),1⟩,⟨(6684,6767),9⟩,⟨(6686,6778),8⟩,⟨(6688,6766),8⟩,⟨(6688,6789),9⟩,⟨(6690,6800),6⟩,⟨(6692,6811),6⟩,⟨(6693,6791),2⟩,⟨(6694,6743),3⟩,⟨(6694,6822),9⟩,⟨(6696,6833),4⟩,⟨(6699,6768),16⟩,⟨(6700,6720),1⟩,⟨(6701,6728),5⟩,⟨(6703,6739),8⟩,⟨(6705,6745),16⟩,⟨(6705,6750),19⟩,⟨(6707,6761),31⟩,⟨(6709,6772),31⟩]
theorem partReport34 : part34.map reportedSlots = reported34 := by decide +kernel
def reported35 : List SlotGroup := [⟨(6710,6770),19⟩,⟨(6711,6722),3⟩,⟨(6711,6783),22⟩,⟨(6713,6794),14⟩,⟨(6715,6805),1⟩,⟨(6716,6747),25⟩,⟨(6722,6724),7⟩,⟨(6726,6733),25⟩,⟨(6727,6749),29⟩,⟨(6728,6744),21⟩,⟨(6730,6755),21⟩,⟨(6732,6766),10⟩]
theorem partReport35 : part35.map reportedSlots = reported35 := by decide +kernel
def reported36 : List SlotGroup := [⟨(6734,6777),6⟩,⟨(6738,6751),3⟩,⟨(7207,7431),1⟩,⟨(7218,7361),2⟩,⟨(7220,7370),1⟩,⟨(7224,7338),1⟩,⟨(7224,7392),1⟩,⟨(7229,7363),2⟩,⟨(7232,7436),2⟩,⟨(7239,7342),1⟩,⟨(7243,7364),2⟩,⟨(7245,7375),3⟩,⟨(7246,7342),1⟩,⟨(7249,7397),3⟩,⟨(7256,7303),4⟩,⟨(7258,7296),2⟩,⟨(7258,7314),2⟩,⟨(7262,7336),1⟩,⟨(7263,7321),2⟩,⟨(7264,7347),2⟩,⟨(7266,7358),1⟩,⟨(7268,7369),4⟩,⟨(7277,7286),1⟩,⟨(7280,7300),2⟩,⟨(7281,7308),11⟩,⟨(7283,7319),2⟩,⟨(7285,7325),3⟩,⟨(7285,7330),2⟩,⟨(7296,7327),1⟩]
theorem partReport36 : part36.map reportedSlots = reported36 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20 ++ reported21 ++ reported22 ++ reported23 ++ reported24 ++ reported25 ++ reported26 ++ reported27 ++ reported28 ++ reported29 ++ reported30 ++ reported31 ++ reported32 ++ reported33 ++ reported34 ++ reported35 ++ reported36
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20,partReport21,partReport22,partReport23,partReport24,partReport25,partReport26,partReport27,partReport28,partReport29,partReport30,partReport31,partReport32,partReport33,partReport34,partReport35,partReport36]
theorem source_report : report = MovingHistogram.lookup 3072 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 3072 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3028
