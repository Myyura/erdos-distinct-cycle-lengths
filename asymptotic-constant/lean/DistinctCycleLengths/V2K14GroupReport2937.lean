module
public import DistinctCycleLengths.V2K14GroupEvidence2937
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2937
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1115,1140),1⟩,⟨(1124,1128),3⟩,⟨(1124,1160),1⟩,⟨(1668,1700),1⟩,⟨(1688,1703),1⟩,⟨(1690,1704),5⟩,⟨(1699,1724),1⟩,⟨(1708,1712),2⟩,⟨(2221,2260),1⟩,⟨(2230,2280),2⟩,⟨(2234,2244),1⟩,⟨(2243,2264),6⟩,⟨(2248,2256),2⟩,⟨(2248,2320),1⟩,⟨(2252,2278),1⟩,⟨(2252,2284),5⟩,⟨(2265,2268),10⟩,⟨(2272,2287),1⟩,⟨(2274,2288),1⟩,⟨(2774,2820),2⟩,⟨(2783,2840),1⟩,⟨(2792,2860),2⟩,⟨(2796,2824),10⟩,⟨(2801,2880),1⟩,⟨(2805,2844),16⟩,⟨(2812,2831),2⟩,⟨(2814,2864),12⟩,⟨(2818,2828),8⟩,⟨(2827,2848),12⟩,⟨(2832,2840),8⟩,⟨(2836,2868),2⟩,⟨(2849,2852),2⟩,⟨(3336,3400),1⟩,⟨(3340,3364),2⟩,⟨(3345,3420),3⟩,⟨(3349,3384),8⟩,⟨(3354,3440),3⟩,⟨(3358,3404),23⟩,⟨(3362,3368),1⟩,⟨(3367,3424),19⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3371,3388),19⟩,⟨(3372,3384),5⟩,⟨(3376,3444),13⟩,⟨(3380,3408),31⟩,⟨(3380,3428),2⟩,⟨(3385,3464),1⟩,⟨(3389,3428),23⟩,⟨(3392,3393),27⟩,⟨(3396,3415),10⟩,⟨(3398,3448),2⟩,⟨(3400,3437),2⟩,⟨(3402,3412),15⟩,⟨(3411,3432),4⟩,⟨(3416,3424),2⟩,⟨(3880,3940),1⟩,⟨(3889,3960),3⟩,⟨(3893,3924),1⟩,⟨(3898,3980),3⟩,⟨(3902,3944),11⟩,⟨(3907,4000),1⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3911,3964),25⟩,⟨(3915,3928),2⟩,⟨(3916,4020),2⟩,⟨(3920,3984),44⟩,⟨(3924,3948),27⟩,⟨(3929,4004),30⟩,⟨(3932,3937),1⟩,⟨(3933,3968),62⟩,⟨(3934,4060),1⟩,⟨(3936,3959),2⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3938,4024),11⟩,⟨(3940,3981),1⟩,⟨(3942,3988),63⟩,⟨(3946,3952),26⟩,⟨(3951,4008),31⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(3955,3972),77⟩,⟨(3956,3968),17⟩,⟨(3960,3990),8⟩,⟨(3960,4028),2⟩,⟨(3964,3992),28⟩,⟨(3964,4012),1⟩,⟨(3973,4012),2⟩,⟨(3976,3977),27⟩,⟨(3980,3999),2⟩,⟨(3986,3996),2⟩,⟨(4433,4500),1⟩,⟨(4451,4540),1⟩,⟨(4455,4504),9⟩,⟨(4460,4560),3⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4464,4524),31⟩,⟨(4468,4488),1⟩,⟨(4469,4580),2⟩,⟨(4473,4544),45⟩,⟨(4477,4508),23⟩,⟨(4478,4600),2⟩,⟨(4482,4564),39⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4486,4528),80⟩,⟨(4490,4492),2⟩,⟨(4491,4584),13⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4495,4548),114⟩,⟨(4496,4512),2⟩,⟨(4499,4512),45⟩,⟨(4500,4534),3⟩,⟨(4500,4604),10⟩,⟨(4504,4556),2⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(4504,4568),90⟩,⟨(4508,4532),102⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(4513,4588),18⟩,⟨(4516,4521),30⟩,⟨(4517,4552),124⟩,⟨(4520,4543),16⟩,⟨(4522,4608),2⟩,⟨(4524,4565),4⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(4526,4572),44⟩,⟨(4530,4536),70⟩,⟨(4535,4592),4⟩,⟨(4539,4556),47⟩,⟨(4540,4552),23⟩,⟨(4544,4574),1⟩,⟨(4548,4576),1⟩,⟨(4560,4561),2⟩,⟨(4995,5080),1⟩,⟨(5004,5100),1⟩,⟨(5008,5064),6⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(5013,5120),3⟩,⟨(5017,5084),21⟩,⟨(5021,5048),2⟩,⟨(5022,5140),2⟩,⟨(5026,5104),35⟩,⟨(5030,5068),24⟩,⟨(5031,5160),1⟩,⟨(5035,5124),37⟩,⟨(5039,5088),67⟩,⟨(5040,5180),1⟩,⟨(5043,5052),3⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5044,5144),37⟩,⟨(5048,5108),140⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5052,5072),39⟩,⟨(5053,5164),19⟩,⟨(5056,5065),3⟩,⟨(5057,5128),117⟩,⟨(5060,5087),1⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5061,5092),137⟩,⟨(5062,5184),5⟩,⟨(5064,5109),2⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5066,5148),70⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5070,5112),185⟩,⟨(5072,5153),1⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5074,5076),38⟩,⟨(5075,5168),22⟩,⟨(5079,5132),126⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5080,5096),32⟩,⟨(5083,5096),115⟩,⟨(5084,5118),22⟩,⟨(5084,5188),2⟩,⟨(5088,5140),6⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(5088,5152),38⟩,⟨(5092,5116),132⟩,⟨(5097,5172),1⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(5100,5105),52⟩,⟨(5101,5136),41⟩,⟨(5104,5127),15⟩,⟨(5108,5149),1⟩,⟨(5114,5120),49⟩,⟨(5123,5140),5⟩,⟨(5124,5136),1⟩,⟨(5552,5604),1⟩,⟨(5557,5660),3⟩,⟨(5561,5624),6⟩,⟨(5566,5680),2⟩,⟨(5570,5644),15⟩,⟨(5574,5608),1⟩,⟨(5575,5700),2⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def reported21 : List SlotGroup := [⟨(5579,5664),32⟩,⟨(5583,5628),17⟩,⟨(5584,5720),1⟩,⟨(5588,5684),40⟩,⟨(5592,5648),54⟩,⟨(5593,5740),2⟩,⟨(5596,5612),1⟩,⟨(5597,5704),35⟩]
theorem partReport21 : part21.map reportedSlots = reported21 := by decide +kernel
def reported22 : List SlotGroup := [⟨(5601,5668),88⟩,⟨(5602,5760),1⟩,⟨(5605,5632),30⟩,⟨(5606,5724),24⟩]
theorem partReport22 : part22.map reportedSlots = reported22 := by decide +kernel
def reported23 : List SlotGroup := [⟨(5610,5688),134⟩]
theorem partReport23 : part23.map reportedSlots = reported23 := by decide +kernel
def reported24 : List SlotGroup := [⟨(5614,5652),88⟩,⟨(5615,5744),12⟩,⟨(5616,5618),1⟩]
theorem partReport24 : part24.map reportedSlots = reported24 := by decide +kernel
def reported25 : List SlotGroup := [⟨(5619,5708),119⟩,⟨(5620,5640),2⟩]
theorem partReport25 : part25.map reportedSlots = reported25 := by decide +kernel
def reported26 : List SlotGroup := [⟨(5623,5672),194⟩,⟨(5624,5662),1⟩,⟨(5624,5764),4⟩]
theorem partReport26 : part26.map reportedSlots = reported26 := by decide +kernel
def reported27 : List SlotGroup := [⟨(5627,5636),24⟩,⟨(5628,5684),1⟩,⟨(5628,5728),49⟩]
theorem partReport27 : part27.map reportedSlots = reported27 := by decide +kernel
def reported28 : List SlotGroup := [⟨(5632,5692),183⟩]
theorem partReport28 : part28.map reportedSlots = reported28 := by decide +kernel
def reported29 : List SlotGroup := [⟨(5636,5656),107⟩,⟨(5636,5728),1⟩,⟨(5637,5748),13⟩,⟨(5640,5649),16⟩]
theorem partReport29 : part29.map reportedSlots = reported29 := by decide +kernel
def reported30 : List SlotGroup := [⟨(5641,5712),109⟩,⟨(5644,5671),21⟩]
theorem partReport30 : part30.map reportedSlots = reported30 := by decide +kernel
def reported31 : List SlotGroup := [⟨(5645,5676),165⟩,⟨(5646,5768),1⟩,⟨(5648,5693),10⟩,⟨(5650,5732),24⟩]
theorem partReport31 : part31.map reportedSlots = reported31 := by decide +kernel
def reported32 : List SlotGroup := [⟨(5652,5715),3⟩,⟨(5654,5696),122⟩]
theorem partReport32 : part32.map reportedSlots = reported32 := by decide +kernel
def reported33 : List SlotGroup := [⟨(5658,5660),99⟩,⟨(5659,5752),1⟩,⟨(5663,5716),39⟩,⟨(5664,5680),53⟩]
theorem partReport33 : part33.map reportedSlots = reported33 := by decide +kernel
def reported34 : List SlotGroup := [⟨(5667,5680),96⟩,⟨(5668,5702),19⟩,⟨(5672,5724),2⟩,⟨(5672,5736),2⟩,⟨(5676,5700),39⟩,⟨(5684,5689),29⟩,⟨(5685,5720),1⟩,⟨(5688,5711),3⟩,⟨(6101,6200),2⟩,⟨(6105,6164),1⟩,⟨(6110,6220),1⟩,⟨(6114,6184),5⟩]
theorem partReport34 : part34.map reportedSlots = reported34 := by decide +kernel
def reported35 : List SlotGroup := [⟨(6119,6240),1⟩,⟨(6123,6204),7⟩,⟨(6132,6224),16⟩,⟨(6136,6188),4⟩,⟨(6137,6280),1⟩,⟨(6141,6244),12⟩,⟨(6145,6208),21⟩,⟨(6146,6300),1⟩,⟨(6149,6172),1⟩,⟨(6150,6264),18⟩,⟨(6154,6228),68⟩,⟨(6158,6192),14⟩,⟨(6159,6284),24⟩]
theorem partReport35 : part35.map reportedSlots = reported35 := by decide +kernel
def reported36 : List SlotGroup := [⟨(6163,6248),70⟩,⟨(6167,6212),60⟩,⟨(6168,6304),12⟩,⟨(6171,6176),1⟩]
theorem partReport36 : part36.map reportedSlots = reported36 := by decide +kernel
def reported37 : List SlotGroup := [⟨(6172,6268),66⟩,⟨(6176,6232),102⟩,⟨(6177,6324),3⟩,⟨(6180,6193),2⟩,⟨(6180,6196),22⟩]
theorem partReport37 : part37.map reportedSlots = reported37 := by decide +kernel
def reported38 : List SlotGroup := [⟨(6181,6288),78⟩,⟨(6184,6215),1⟩]
theorem partReport38 : part38.map reportedSlots = reported38 := by decide +kernel
def reported39 : List SlotGroup := [⟨(6185,6252),145⟩,⟨(6186,6344),2⟩,⟨(6188,6237),1⟩]
theorem partReport39 : part39.map reportedSlots = reported39 := by decide +kernel
def reported40 : List SlotGroup := [⟨(6189,6216),66⟩,⟨(6190,6308),19⟩,⟨(6192,6259),1⟩,⟨(6194,6272),90⟩,⟨(6196,6281),1⟩]
theorem partReport40 : part40.map reportedSlots = reported40 := by decide +kernel
def reported41 : List SlotGroup := [⟨(6198,6236),103⟩,⟨(6199,6328),6⟩,⟨(6200,6202),18⟩,⟨(6203,6292),67⟩]
theorem partReport41 : part41.map reportedSlots = reported41 := by decide +kernel
def reported42 : List SlotGroup := [⟨(6204,6224),12⟩,⟨(6207,6256),119⟩,⟨(6208,6246),11⟩]
theorem partReport42 : part42.map reportedSlots = reported42 := by decide +kernel
def reported43 : List SlotGroup := [⟨(6211,6220),59⟩,⟨(6212,6268),4⟩,⟨(6212,6312),11⟩,⟨(6216,6276),62⟩,⟨(6216,6290),4⟩]
theorem partReport43 : part43.map reportedSlots = reported43 := by decide +kernel
def reported44 : List SlotGroup := [⟨(6220,6240),81⟩,⟨(6220,6312),1⟩,⟨(6224,6233),45⟩,⟨(6225,6296),21⟩,⟨(6228,6255),24⟩]
theorem partReport44 : part44.map reportedSlots = reported44 := by decide +kernel
def reported45 : List SlotGroup := [⟨(6229,6260),54⟩,⟨(6232,6277),6⟩,⟨(6234,6316),1⟩,⟨(6236,6299),2⟩,⟨(6238,6280),17⟩,⟨(6242,6244),48⟩,⟨(6247,6300),1⟩,⟨(6248,6264),14⟩,⟨(6251,6264),16⟩,⟨(6268,6273),1⟩,⟨(6645,6740),1⟩,⟨(6676,6764),2⟩,⟨(6685,6784),4⟩,⟨(6689,6748),7⟩,⟨(6694,6804),4⟩,⟨(6698,6768),6⟩,⟨(6702,6732),1⟩,⟨(6703,6824),4⟩]
theorem partReport45 : part45.map reportedSlots = reported45 := by decide +kernel
def reported46 : List SlotGroup := [⟨(6707,6788),16⟩,⟨(6711,6752),12⟩,⟨(6712,6844),5⟩,⟨(6716,6808),19⟩,⟨(6717,6900),1⟩,⟨(6720,6772),13⟩,⟨(6721,6864),7⟩,⟨(6725,6828),19⟩,⟨(6729,6792),30⟩,⟨(6730,6884),6⟩,⟨(6733,6756),8⟩,⟨(6734,6848),21⟩,⟨(6738,6812),37⟩,⟨(6739,6904),6⟩]
theorem partReport46 : part46.map reportedSlots = reported46 := by decide +kernel
def reported47 : List SlotGroup := [⟨(6742,6776),24⟩,⟨(6743,6868),27⟩,⟨(6747,6832),51⟩,⟨(6751,6796),34⟩,⟨(6752,6888),6⟩,⟨(6755,6760),7⟩,⟨(6756,6852),25⟩]
theorem partReport47 : part47.map reportedSlots = reported47 := by decide +kernel
def reported48 : List SlotGroup := [⟨(6760,6816),36⟩,⟨(6761,6908),3⟩,⟨(6764,6777),10⟩,⟨(6764,6780),19⟩,⟨(6765,6872),19⟩,⟨(6768,6799),8⟩,⟨(6769,6836),45⟩,⟨(6772,6821),7⟩,⟨(6773,6800),35⟩,⟨(6774,6892),3⟩,⟨(6776,6843),4⟩]
theorem partReport48 : part48.map reportedSlots = reported48 := by decide +kernel
def reported49 : List SlotGroup := [⟨(6778,6856),17⟩,⟨(6782,6820),37⟩,⟨(6783,6912),1⟩,⟨(6784,6786),19⟩,⟨(6784,6887),1⟩,⟨(6787,6876),5⟩,⟨(6788,6808),9⟩,⟨(6791,6840),23⟩,⟨(6792,6830),4⟩,⟨(6795,6804),26⟩,⟨(6796,6852),4⟩,⟨(6800,6860),4⟩,⟨(6804,6824),21⟩,⟨(6808,6817),15⟩,⟨(6812,6839),5⟩,⟨(6813,6844),7⟩]
theorem partReport49 : part49.map reportedSlots = reported49 := by decide +kernel
def reported50 : List SlotGroup := [⟨(6826,6828),5⟩,⟨(7233,7288),1⟩,⟨(7247,7364),1⟩,⟨(7251,7328),2⟩,⟨(7269,7368),1⟩,⟨(7273,7332),2⟩,⟨(7278,7388),3⟩,⟨(7282,7352),3⟩,⟨(7286,7316),1⟩,⟨(7287,7408),1⟩,⟨(7291,7372),4⟩,⟨(7295,7336),1⟩,⟨(7296,7428),1⟩,⟨(7300,7392),2⟩,⟨(7301,7484),1⟩,⟨(7304,7356),3⟩,⟨(7305,7448),3⟩,⟨(7309,7412),4⟩,⟨(7313,7376),4⟩,⟨(7314,7468),3⟩,⟨(7317,7340),2⟩,⟨(7318,7432),4⟩,⟨(7322,7396),5⟩,⟨(7324,7431),1⟩,⟨(7326,7360),6⟩,⟨(7331,7416),1⟩,⟨(7335,7380),3⟩,⟨(7336,7396),1⟩,⟨(7339,7344),2⟩,⟨(7340,7436),1⟩,⟨(7344,7400),3⟩,⟨(7348,7361),4⟩,⟨(7348,7364),2⟩,⟨(7352,7383),2⟩,⟨(7353,7420),2⟩,⟨(7357,7384),3⟩,⟨(7360,7427),1⟩,⟨(7366,7404),1⟩,⟨(7368,7370),1⟩,⟨(7372,7392),1⟩,⟨(7375,7424),1⟩,⟨(7376,7414),1⟩,⟨(7379,7388),3⟩]
theorem partReport50 : part50.map reportedSlots = reported50 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20 ++ reported21 ++ reported22 ++ reported23 ++ reported24 ++ reported25 ++ reported26 ++ reported27 ++ reported28 ++ reported29 ++ reported30 ++ reported31 ++ reported32 ++ reported33 ++ reported34 ++ reported35 ++ reported36 ++ reported37 ++ reported38 ++ reported39 ++ reported40 ++ reported41 ++ reported42 ++ reported43 ++ reported44 ++ reported45 ++ reported46 ++ reported47 ++ reported48 ++ reported49 ++ reported50
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20,partReport21,partReport22,partReport23,partReport24,partReport25,partReport26,partReport27,partReport28,partReport29,partReport30,partReport31,partReport32,partReport33,partReport34,partReport35,partReport36,partReport37,partReport38,partReport39,partReport40,partReport41,partReport42,partReport43,partReport44,partReport45,partReport46,partReport47,partReport48,partReport49,partReport50]
theorem source_report : report = MovingHistogram.lookup 2981 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2981 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2937
