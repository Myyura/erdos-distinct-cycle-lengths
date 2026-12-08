module
public import DistinctCycleLengths.V2K14GroupEvidence2792
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2792
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1132,1149),2⟩,⟨(1134,1152),1⟩,⟨(1144,1149),1⟩,⟨(1691,1721),1⟩,⟨(1694,1711),2⟩,⟨(1701,1728),2⟩,⟨(1705,1726),1⟩,⟨(1708,1716),3⟩,⟨(1721,1722),3⟩,⟨(2250,2293),3⟩,⟨(2253,2283),1⟩,⟨(2264,2298),2⟩,⟨(2267,2288),5⟩,⟨(2270,2278),2⟩,⟨(2273,2287),1⟩,⟨(2278,2303),1⟩,⟨(2281,2293),11⟩,⟨(2283,2284),3⟩,⟨(2295,2298),1⟩,⟨(2809,2865),1⟩,⟨(2812,2855),1⟩,⟨(2823,2870),1⟩,⟨(2826,2860),12⟩,⟨(2835,2880),1⟩,⟨(2837,2875),1⟩,⟨(2840,2865),13⟩,⟨(2843,2855),15⟩,⟨(2845,2846),3⟩,⟨(2850,2860),11⟩,⟨(2851,2880),2⟩,⟨(2854,2870),4⟩,⟨(2855,2874),2⟩,⟨(2857,2860),19⟩,⟨(2865,2871),1⟩,⟨(2868,2875),1⟩,⟨(3368,3437),1⟩,⟨(3382,3442),1⟩,⟨(3385,3432),11⟩,⟨(3388,3422),3⟩,⟨(3396,3447),1⟩,⟨(3399,3437),16⟩,⟨(3402,3427),31⟩,⟨(3405,3417),2⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3410,3452),1⟩,⟨(3413,3442),23⟩,⟨(3416,3432),51⟩,⟨(3417,3436),2⟩,⟨(3419,3422),25⟩,⟨(3422,3450),2⟩,⟨(3424,3457),1⟩,⟨(3427,3433),22⟩,⟨(3427,3447),7⟩,⟨(3430,3437),13⟩,⟨(3432,3447),2⟩,⟨(3438,3462),1⟩,⟨(3441,3452),1⟩,⟨(3442,3444),1⟩,⟨(3927,4009),1⟩,⟨(3930,3999),1⟩,⟨(3941,4014),1⟩,⟨(3944,4004),8⟩,⟨(3947,3994),5⟩,⟨(3955,4019),1⟩,⟨(3958,4009),26⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3961,3999),31⟩,⟨(3964,3989),2⟩,⟨(3969,4024),2⟩,⟨(3972,4014),25⟩,⟨(3975,4004),76⟩,⟨(3978,3994),43⟩,⟨(3979,3998),1⟩,⟨(3981,3984),2⟩,⟨(3983,4029),2⟩,⟨(3984,4012),2⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3986,4019),20⟩,⟨(3989,3995),21⟩,⟨(3989,4009),83⟩,⟨(3989,4026),1⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(3992,3999),86⟩,⟨(3994,4009),19⟩,⟨(4000,4024),5⟩,⟨(4003,4014),28⟩,⟨(4004,4006),29⟩,⟨(4009,4020),3⟩,⟨(4011,4039),1⟩,⟨(4017,4019),2⟩,⟨(4489,4571),1⟩,⟨(4503,4576),10⟩,⟨(4506,4566),3⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4517,4581),29⟩,⟨(4520,4571),33⟩,⟨(4528,4596),2⟩,⟨(4531,4586),31⟩,⟨(4534,4576),88⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4537,4566),44⟩,⟨(4540,4556),2⟩,⟨(4542,4601),2⟩,⟨(4545,4591),38⟩,⟨(4548,4581),92⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4551,4571),152⟩,⟨(4551,4588),1⟩,⟨(4554,4561),37⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(4556,4571),18⟩,⟨(4556,4606),2⟩,⟨(4559,4596),23⟩,⟨(4561,4585),17⟩,⟨(4562,4586),68⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(4565,4576),134⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(4566,4568),83⟩,⟨(4566,4599),2⟩,⟨(4571,4582),38⟩,⟨(4573,4601),5⟩,⟨(4576,4591),27⟩,⟨(4576,4596),2⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(4579,4581),51⟩,⟨(4586,4593),2⟩,⟨(4590,4596),2⟩,⟨(5045,5153),1⟩,⟨(5048,5143),1⟩,⟨(5059,5158),1⟩,⟨(5062,5148),12⟩,⟨(5065,5138),3⟩,⟨(5076,5153),15⟩,⟨(5079,5143),33⟩,⟨(5082,5133),2⟩,⟨(5087,5168),2⟩,⟨(5090,5158),25⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5093,5148),89⟩,⟨(5096,5138),42⟩,⟨(5099,5128),3⟩,⟨(5101,5173),1⟩,⟨(5104,5163),39⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5107,5153),115⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5110,5143),141⟩,⟨(5113,5133),53⟩,⟨(5115,5178),1⟩,⟨(5116,5123),3⟩,⟨(5118,5133),1⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5118,5168),37⟩,⟨(5121,5158),121⟩,⟨(5123,5147),11⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5124,5148),182⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5127,5138),144⟩,⟨(5128,5130),37⟩,⟨(5128,5161),7⟩,⟨(5129,5183),1⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5132,5173),26⟩,⟨(5133,5144),76⟩,⟨(5135,5163),71⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(5138,5153),128⟩,⟨(5138,5158),32⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(5141,5143),139⟩,⟨(5143,5172),1⟩,⟨(5146,5178),7⟩,⟨(5148,5155),47⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def reported21 : List SlotGroup := [⟨(5149,5168),22⟩,⟨(5152,5158),44⟩,⟨(5153,5169),3⟩,⟨(5163,5166),2⟩,⟨(5163,5173),1⟩,⟨(5604,5725),1⟩,⟨(5607,5715),3⟩,⟨(5621,5720),13⟩,⟨(5624,5710),2⟩,⟨(5635,5725),12⟩,⟨(5638,5715),19⟩,⟨(5641,5705),1⟩,⟨(5649,5730),16⟩,⟨(5652,5720),56⟩]
theorem partReport21 : part21.map reportedSlots = reported21 := by decide +kernel
def reported22 : List SlotGroup := [⟨(5655,5710),32⟩,⟨(5658,5700),3⟩,⟨(5663,5735),24⟩,⟨(5666,5725),108⟩]
theorem partReport22 : part22.map reportedSlots = reported22 := by decide +kernel
def reported23 : List SlotGroup := [⟨(5669,5715),110⟩,⟨(5672,5705),55⟩,⟨(5675,5695),1⟩,⟨(5677,5740),32⟩]
theorem partReport23 : part23.map reportedSlots = reported23 := by decide +kernel
def reported24 : List SlotGroup := [⟨(5680,5730),113⟩]
theorem partReport24 : part24.map reportedSlots = reported24 := by decide +kernel
def reported25 : List SlotGroup := [⟨(5683,5720),177⟩,⟨(5685,5709),1⟩]
theorem partReport25 : part25.map reportedSlots = reported25 := by decide +kernel
def reported26 : List SlotGroup := [⟨(5686,5710),156⟩,⟨(5689,5700),36⟩,⟨(5690,5692),1⟩,⟨(5690,5723),6⟩]
theorem partReport26 : part26.map reportedSlots = reported26 := by decide +kernel
def reported27 : List SlotGroup := [⟨(5691,5745),24⟩,⟨(5694,5735),97⟩,⟨(5695,5706),20⟩,⟨(5695,5737),4⟩]
theorem partReport27 : part27.map reportedSlots = reported27 := by decide +kernel
def reported28 : List SlotGroup := [⟨(5697,5725),154⟩]
theorem partReport28 : part28.map reportedSlots = reported28 := by decide +kernel
def reported29 : List SlotGroup := [⟨(5700,5715),178⟩]
theorem partReport29 : part29.map reportedSlots = reported29 := by decide +kernel
def reported30 : List SlotGroup := [⟨(5700,5720),51⟩,⟨(5702,5760),1⟩,⟨(5703,5705),110⟩,⟨(5705,5734),19⟩,⟨(5705,5750),12⟩]
theorem partReport30 : part30.map reportedSlots = reported30 := by decide +kernel
def reported31 : List SlotGroup := [⟨(5708,5740),72⟩,⟨(5710,5717),112⟩]
theorem partReport31 : part31.map reportedSlots = reported31 := by decide +kernel
def reported32 : List SlotGroup := [⟨(5711,5730),87⟩]
theorem partReport32 : part32.map reportedSlots = reported32 := by decide +kernel
def reported33 : List SlotGroup := [⟨(5714,5720),117⟩,⟨(5715,5731),20⟩,⟨(5719,5755),2⟩,⟨(5722,5745),24⟩,⟨(5725,5728),26⟩]
theorem partReport33 : part33.map reportedSlots = reported33 := by decide +kernel
def reported34 : List SlotGroup := [⟨(5725,5735),26⟩,⟨(5736,5750),1⟩,⟨(5739,5740),2⟩,⟨(6163,6297),2⟩,⟨(6166,6287),1⟩,⟨(6180,6292),3⟩,⟨(6183,6282),1⟩,⟨(6191,6307),1⟩,⟨(6194,6297),7⟩,⟨(6197,6287),10⟩,⟨(6200,6277),1⟩,⟨(6205,6312),1⟩,⟨(6208,6302),11⟩,⟨(6211,6292),26⟩,⟨(6214,6282),27⟩,⟨(6217,6272),1⟩,⟨(6222,6307),10⟩,⟨(6225,6297),49⟩]
theorem partReport34 : part34.map reportedSlots = reported34 := by decide +kernel
def reported35 : List SlotGroup := [⟨(6228,6287),73⟩,⟨(6231,6277),14⟩,⟨(6234,6267),1⟩,⟨(6236,6312),16⟩,⟨(6239,6302),59⟩]
theorem partReport35 : part35.map reportedSlots = reported35 := by decide +kernel
def reported36 : List SlotGroup := [⟨(6242,6292),117⟩,⟨(6245,6282),70⟩,⟨(6247,6327),1⟩]
theorem partReport36 : part36.map reportedSlots = reported36 := by decide +kernel
def reported37 : List SlotGroup := [⟨(6248,6272),26⟩,⟨(6250,6317),8⟩,⟨(6251,6262),1⟩,⟨(6253,6307),52⟩]
theorem partReport37 : part37.map reportedSlots = reported37 := by decide +kernel
def reported38 : List SlotGroup := [⟨(6256,6297),117⟩,⟨(6257,6299),1⟩]
theorem partReport38 : part38.map reportedSlots = reported38 := by decide +kernel
def reported39 : List SlotGroup := [⟨(6259,6287),133⟩]
theorem partReport39 : part39.map reportedSlots = reported39 := by decide +kernel
def reported40 : List SlotGroup := [⟨(6262,6277),76⟩,⟨(6262,6282),7⟩,⟨(6264,6322),9⟩,⟨(6265,6267),20⟩,⟨(6267,6296),26⟩,⟨(6267,6312),51⟩]
theorem partReport40 : part40.map reportedSlots = reported40 := by decide +kernel
def reported41 : List SlotGroup := [⟨(6270,6302),88⟩,⟨(6272,6279),65⟩,⟨(6272,6310),12⟩]
theorem partReport41 : part41.map reportedSlots = reported41 := by decide +kernel
def reported42 : List SlotGroup := [⟨(6273,6292),109⟩]
theorem partReport42 : part42.map reportedSlots = reported42 := by decide +kernel
def reported43 : List SlotGroup := [⟨(6276,6282),95⟩,⟨(6277,6293),52⟩,⟨(6278,6327),16⟩,⟨(6281,6317),34⟩]
theorem partReport43 : part43.map reportedSlots = reported43 := by decide +kernel
def reported44 : List SlotGroup := [⟨(6282,6307),9⟩,⟨(6284,6307),48⟩,⟨(6287,6290),82⟩]
theorem partReport44 : part44.map reportedSlots = reported44 := by decide +kernel
def reported45 : List SlotGroup := [⟨(6287,6297),68⟩,⟨(6292,6304),19⟩,⟨(6292,6332),5⟩,⟨(6295,6322),10⟩,⟨(6297,6318),1⟩,⟨(6298,6312),11⟩,⟨(6301,6302),19⟩,⟨(6307,6315),1⟩,⟨(6309,6327),1⟩,⟨(6725,6859),2⟩,⟨(6739,6864),2⟩,⟨(6750,6879),1⟩,⟨(6753,6869),1⟩,⟨(6756,6859),8⟩,⟨(6759,6849),1⟩,⟨(6767,6874),4⟩,⟨(6770,6864),10⟩,⟨(6773,6854),3⟩,⟨(6781,6879),3⟩,⟨(6784,6869),11⟩,⟨(6787,6859),12⟩]
theorem partReport45 : part45.map reportedSlots = reported45 := by decide +kernel
def reported46 : List SlotGroup := [⟨(6790,6849),8⟩,⟨(6795,6884),6⟩,⟨(6798,6874),19⟩,⟨(6801,6864),28⟩,⟨(6804,6854),32⟩,⟨(6807,6844),3⟩,⟨(6809,6889),2⟩,⟨(6812,6879),20⟩,⟨(6815,6869),33⟩,⟨(6818,6859),47⟩]
theorem partReport46 : part46.map reportedSlots = reported46 := by decide +kernel
def reported47 : List SlotGroup := [⟨(6821,6849),19⟩,⟨(6823,6894),3⟩,⟨(6824,6839),3⟩,⟨(6826,6884),15⟩,⟨(6829,6858),2⟩,⟨(6829,6874),26⟩,⟨(6832,6864),41⟩,⟨(6834,6841),5⟩,⟨(6834,6872),7⟩,⟨(6835,6854),44⟩,⟨(6837,6899),4⟩,⟨(6838,6844),18⟩]
theorem partReport47 : part47.map reportedSlots = reported47 := by decide +kernel
def reported48 : List SlotGroup := [⟨(6839,6855),17⟩,⟨(6839,6886),6⟩,⟨(6840,6889),17⟩,⟨(6843,6879),22⟩,⟨(6844,6869),9⟩,⟨(6844,6900),1⟩,⟨(6846,6869),22⟩,⟨(6849,6852),25⟩,⟨(6849,6859),36⟩,⟨(6849,6883),3⟩,⟨(6851,6904),2⟩,⟨(6854,6866),24⟩,⟨(6854,6894),14⟩]
theorem partReport48 : part48.map reportedSlots = reported48 := by decide +kernel
def reported49 : List SlotGroup := [⟨(6857,6884),13⟩,⟨(6859,6880),6⟩,⟨(6860,6874),15⟩,⟨(6863,6864),20⟩,⟨(6865,6909),2⟩,⟨(6868,6899),4⟩,⟨(6869,6877),5⟩,⟨(6871,6889),3⟩,⟨(6874,6879),4⟩,⟨(6884,6888),1⟩,⟨(7267,7436),1⟩,⟨(7298,7436),1⟩,⟨(7315,7431),2⟩,⟨(7326,7446),1⟩,⟨(7332,7426),1⟩,⟨(7337,7461),1⟩,⟨(7343,7441),3⟩,⟨(7346,7431),3⟩,⟨(7357,7446),1⟩,⟨(7360,7436),1⟩,⟨(7363,7426),2⟩,⟨(7371,7451),2⟩,⟨(7377,7431),3⟩,⟨(7380,7421),3⟩,⟨(7385,7456),3⟩,⟨(7388,7446),2⟩,⟨(7391,7436),5⟩,⟨(7394,7426),4⟩,⟨(7397,7416),2⟩,⟨(7399,7461),1⟩,⟨(7402,7451),3⟩,⟨(7405,7441),3⟩,⟨(7406,7431),1⟩,⟨(7406,7462),1⟩,⟨(7408,7431),5⟩,⟨(7411,7421),3⟩,⟨(7413,7466),1⟩,⟨(7416,7428),3⟩,⟨(7416,7456),1⟩,⟨(7419,7446),1⟩,⟨(7421,7442),3⟩,⟨(7422,7436),1⟩,⟨(7425,7426),3⟩,⟨(7426,7456),1⟩,⟨(7427,7471),1⟩,⟨(7431,7439),2⟩,⟨(7433,7451),2⟩,⟨(7436,7441),2⟩,⟨(7441,7476),1⟩]
theorem partReport49 : part49.map reportedSlots = reported49 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20 ++ reported21 ++ reported22 ++ reported23 ++ reported24 ++ reported25 ++ reported26 ++ reported27 ++ reported28 ++ reported29 ++ reported30 ++ reported31 ++ reported32 ++ reported33 ++ reported34 ++ reported35 ++ reported36 ++ reported37 ++ reported38 ++ reported39 ++ reported40 ++ reported41 ++ reported42 ++ reported43 ++ reported44 ++ reported45 ++ reported46 ++ reported47 ++ reported48 ++ reported49
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20,partReport21,partReport22,partReport23,partReport24,partReport25,partReport26,partReport27,partReport28,partReport29,partReport30,partReport31,partReport32,partReport33,partReport34,partReport35,partReport36,partReport37,partReport38,partReport39,partReport40,partReport41,partReport42,partReport43,partReport44,partReport45,partReport46,partReport47,partReport48,partReport49]
theorem source_report : report = MovingHistogram.lookup 2836 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2836 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2792
