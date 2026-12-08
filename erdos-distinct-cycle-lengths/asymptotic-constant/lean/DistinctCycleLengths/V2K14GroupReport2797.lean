module
public import DistinctCycleLengths.V2K14GroupEvidence2797
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2797
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1074,1236),1⟩,⟨(1128,1198),1⟩,⟨(1134,1139),1⟩,⟨(1638,1835),1⟩,⟨(1660,1731),1⟩,⟨(1665,1816),2⟩,⟨(1671,1757),2⟩,⟨(1698,1738),5⟩,⟨(1719,1725),3⟩,⟨(2162,2355),1⟩,⟨(2175,2453),3⟩,⟨(2202,2434),2⟩,⟨(2229,2415),1⟩,⟨(2235,2356),5⟩,⟨(2240,2322),1⟩,⟨(2259,2295),7⟩,⟨(2262,2337),8⟩,⟨(2268,2278),3⟩,⟨(2605,2985),1⟩,⟨(2702,2925),1⟩,⟨(2712,3071),2⟩,⟨(2761,2919),2⟩,⟨(2766,3033),1⟩,⟨(2772,2974),8⟩,⟨(2780,2892),18⟩,⟨(2799,2865),1⟩,⟨(2799,2955),16⟩,⟨(2805,2896),2⟩,⟨(2820,2995),1⟩,⟨(2826,2936),14⟩,⟨(2832,2877),10⟩,⟨(2839,2886),4⟩,⟨(2858,2859),9⟩,⟨(3204,3549),1⟩,⟨(3282,3516),3⟩,⟨(3301,3489),21⟩,⟨(3303,3651),3⟩,⟨(3309,3592),7⟩,⟨(3320,3462),4⟩,⟨(3330,3632),5⟩,⟨(3336,3573),10⟩,⟨(3342,3514),3⟩,⟨(3360,3483),1⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3363,3554),8⟩,⟨(3369,3495),27⟩,⟨(3379,3456),29⟩,⟨(3384,3594),1⟩,⟨(3390,3535),8⟩,⟨(3396,3476),41⟩,⟨(3398,3429),30⟩,⟨(3423,3457),18⟩,⟨(3438,3450),1⟩,⟨(3725,4146),1⟩,⟨(3803,4113),4⟩,⟨(3819,4229),2⟩,⟨(3822,4086),17⟩,⟨(3840,4269),1⟩,⟨(3841,4059),1⟩,⟨(3846,4210),8⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3873,4191),28⟩,⟨(3879,4132),1⟩,⟨(3881,4080),3⟩,⟨(3900,4053),52⟩,⟨(3900,4172),30⟩,⟨(3906,4113),21⟩,⟨(3919,4026),25⟩,⟨(3927,4153),25⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3933,4094),74⟩,⟨(3938,3999),1⟩,⟨(3939,4035),1⟩,⟨(3954,4134),7⟩,⟨(3960,4075),77⟩,⟨(3966,4016),32⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(3978,4020),33⟩,⟨(3987,4056),22⟩,⟨(3993,3997),93⟩,⟨(4014,4037),5⟩,⟨(4168,4776),1⟩,⟨(4324,4710),1⟩,⟨(4343,4683),16⟩,⟨(4350,4906),3⟩,⟨(4356,4847),3⟩,⟨(4362,4656),4⟩,⟨(4383,4828),5⟩,⟨(4402,4677),4⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4410,4809),17⟩,⟨(4421,4650),37⟩,⟨(4437,4790),30⟩,⟨(4440,4623),22⟩,⟨(4443,4731),21⟩,⟨(4458,4830),3⟩,⟨(4459,4596),1⟩,⟨(4464,4771),26⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4470,4712),92⟩,⟨(4476,4653),3⟩,⟨(4480,4644),4⟩,⟨(4491,4752),9⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4497,4693),140⟩,⟨(4499,4617),44⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(4503,4634),26⟩,⟨(4518,4590),105⟩,⟨(4518,4733),11⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(4524,4674),63⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(4530,4615),151⟩,⟨(4537,4563),23⟩,⟨(4551,4655),4⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(4557,4596),160⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(4577,4584),48⟩,⟨(4845,5307),4⟩,⟨(4860,5543),2⟩,⟨(4864,5280),21⟩,⟨(4883,5253),3⟩,⟨(4887,5524),1⟩,⟨(4893,5465),1⟩,⟨(4914,5505),2⟩,⟨(4920,5446),7⟩,⟨(4923,5274),2⟩,⟨(4942,5247),30⟩,⟨(4947,5427),14⟩,⟨(4961,5220),31⟩,⟨(4974,5408),30⟩,⟨(4980,5193),1⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(4980,5349),17⟩,⟨(5001,5241),2⟩,⟨(5001,5389),47⟩,⟨(5007,5330),71⟩,⟨(5013,5271),1⟩,⟨(5020,5214),33⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5028,5370),37⟩,⟨(5034,5311),118⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5039,5187),95⟩,⟨(5040,5252),28⟩,⟨(5055,5351),7⟩,⟨(5058,5160),29⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5061,5292),132⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5067,5233),107⟩,⟨(5077,5133),4⟩,⟨(5079,5208),2⟩,⟨(5082,5332),4⟩,⟨(5088,5273),66⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5094,5214),213⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(5098,5181),48⟩,⟨(5100,5155),40⟩,⟨(5115,5254),11⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(5117,5154),182⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def reported21 : List SlotGroup := [⟨(5121,5195),138⟩]
theorem partReport21 : part21.map reportedSlots = reported21 := by decide +kernel
def reported22 : List SlotGroup := [⟨(5127,5136),150⟩,⟨(5142,5235),1⟩,⟨(5148,5176),38⟩,⟨(5157,5175),2⟩,⟨(5366,5904),1⟩]
theorem partReport22 : part22.map reportedSlots = reported22 := by decide +kernel
def reported23 : List SlotGroup := [⟨(5385,5877),18⟩,⟨(5397,6161),1⟩,⟨(5404,5850),1⟩,⟨(5444,5871),3⟩,⟨(5457,6064),6⟩,⟨(5463,5844),28⟩,⟨(5478,6104),1⟩,⟨(5482,5817),17⟩,⟨(5484,6045),15⟩,⟨(5501,5790),1⟩,⟨(5505,6085),2⟩,⟨(5511,6026),24⟩,⟨(5517,5967),8⟩,⟨(5522,5838),2⟩,⟨(5538,6007),17⟩,⟨(5541,5811),35⟩]
theorem partReport23 : part23.map reportedSlots = reported23 := by decide +kernel
def reported24 : List SlotGroup := [⟨(5544,5948),55⟩,⟨(5560,5784),73⟩,⟨(5565,5988),20⟩]
theorem partReport24 : part24.map reportedSlots = reported24 := by decide +kernel
def reported25 : List SlotGroup := [⟨(5571,5929),131⟩,⟨(5577,5870),20⟩,⟨(5579,5757),28⟩,⟨(5592,5969),15⟩]
theorem partReport25 : part25.map reportedSlots = reported25 := by decide +kernel
def reported26 : List SlotGroup := [⟨(5598,5910),132⟩,⟨(5600,5805),4⟩]
theorem partReport26 : part26.map reportedSlots = reported26 := by decide +kernel
def reported27 : List SlotGroup := [⟨(5604,5851),75⟩,⟨(5619,5778),36⟩,⟨(5619,5950),3⟩]
theorem partReport27 : part27.map reportedSlots = reported27 := by decide +kernel
def reported28 : List SlotGroup := [⟨(5625,5891),92⟩]
theorem partReport28 : part28.map reportedSlots = reported28 := by decide +kernel
def reported29 : List SlotGroup := [⟨(5631,5832),198⟩]
theorem partReport29 : part29.map reportedSlots = reported29 := by decide +kernel
def reported30 : List SlotGroup := [⟨(5637,5773),24⟩,⟨(5638,5751),140⟩,⟨(5646,5931),2⟩]
theorem partReport30 : part30.map reportedSlots = reported30 := by decide +kernel
def reported31 : List SlotGroup := [⟨(5652,5872),46⟩,⟨(5657,5724),130⟩]
theorem partReport31 : part31.map reportedSlots = reported31 := by decide +kernel
def reported32 : List SlotGroup := [⟨(5658,5813),193⟩]
theorem partReport32 : part32.map reportedSlots = reported32 := by decide +kernel
def reported33 : List SlotGroup := [⟨(5664,5754),113⟩,⟨(5670,5695),1⟩,⟨(5676,5697),34⟩,⟨(5678,5772),2⟩]
theorem partReport33 : part33.map reportedSlots = reported33 := by decide +kernel
def reported34 : List SlotGroup := [⟨(5685,5794),102⟩]
theorem partReport34 : part34.map reportedSlots = reported34 := by decide +kernel
def reported35 : List SlotGroup := [⟨(5691,5735),198⟩]
theorem partReport35 : part35.map reportedSlots = reported35 := by decide +kernel
def reported36 : List SlotGroup := [⟨(5697,5745),30⟩,⟨(5712,5775),25⟩,⟨(5716,5718),115⟩,⟨(5887,6501),3⟩,⟨(5906,6474),6⟩,⟨(5907,6798),1⟩,⟨(5925,6447),1⟩,⟨(5961,6760),1⟩,⟨(5965,6468),3⟩,⟨(5984,6441),12⟩]
theorem partReport36 : part36.map reportedSlots = reported36 := by decide +kernel
def reported37 : List SlotGroup := [⟨(6003,6414),9⟩,⟨(6015,6722),2⟩,⟨(6021,6663),3⟩,⟨(6027,6604),1⟩,⟨(6043,6435),3⟩,⟨(6048,6644),17⟩,⟨(6054,6585),7⟩,⟨(6062,6408),24⟩,⟨(6069,6684),1⟩,⟨(6075,6625),18⟩,⟨(6081,6381),36⟩,⟨(6081,6566),23⟩,⟨(6100,6354),13⟩,⟨(6102,6606),10⟩]
theorem partReport37 : part37.map reportedSlots = reported37 := by decide +kernel
def reported38 : List SlotGroup := [⟨(6108,6547),42⟩,⟨(6114,6488),5⟩,⟨(6121,6402),1⟩,⟨(6129,6587),10⟩,⟨(6135,6528),78⟩,⟨(6140,6375),29⟩]
theorem partReport38 : part38.map reportedSlots = reported38 := by decide +kernel
def reported39 : List SlotGroup := [⟨(6141,6469),56⟩,⟨(6147,6410),4⟩,⟨(6156,6568),9⟩,⟨(6159,6348),69⟩,⟨(6162,6509),61⟩]
theorem partReport39 : part39.map reportedSlots = reported39 := by decide +kernel
def reported40 : List SlotGroup := [⟨(6168,6450),92⟩,⟨(6174,6391),15⟩,⟨(6178,6321),54⟩,⟨(6183,6549),1⟩]
theorem partReport40 : part40.map reportedSlots = reported40 := by decide +kernel
def reported41 : List SlotGroup := [⟨(6189,6490),53⟩,⟨(6195,6431),146⟩]
theorem partReport41 : part41.map reportedSlots = reported41 := by decide +kernel
def reported42 : List SlotGroup := [⟨(6197,6294),20⟩,⟨(6201,6372),63⟩,⟨(6216,6267),3⟩,⟨(6216,6471),21⟩,⟨(6218,6342),14⟩]
theorem partReport42 : part42.map reportedSlots = reported42 := by decide +kernel
def reported43 : List SlotGroup := [⟨(6222,6412),103⟩]
theorem partReport43 : part43.map reportedSlots = reported43 := by decide +kernel
def reported44 : List SlotGroup := [⟨(6228,6353),136⟩,⟨(6234,6294),7⟩]
theorem partReport44 : part44.map reportedSlots = reported44 := by decide +kernel
def reported45 : List SlotGroup := [⟨(6237,6315),70⟩,⟨(6243,6452),2⟩,⟨(6249,6393),49⟩]
theorem partReport45 : part45.map reportedSlots = reported45 := by decide +kernel
def reported46 : List SlotGroup := [⟨(6255,6334),120⟩]
theorem partReport46 : part46.map reportedSlots = reported46 := by decide +kernel
def reported47 : List SlotGroup := [⟨(6256,6288),117⟩,⟨(6261,6275),46⟩,⟨(6270,6433),1⟩,⟨(6276,6374),8⟩,⟨(6277,6336),1⟩]
theorem partReport47 : part47.map reportedSlots = reported47 := by decide +kernel
def reported48 : List SlotGroup := [⟨(6282,6315),64⟩,⟨(6296,6309),14⟩,⟨(6408,7098),2⟩,⟨(6427,7071),4⟩,⟨(6446,7044),3⟩,⟨(6486,7065),1⟩,⟨(6505,7038),5⟩,⟨(6524,7011),5⟩,⟨(6531,7300),1⟩,⟨(6552,7340),1⟩,⟨(6558,7281),4⟩,⟨(6583,7005),10⟩,⟨(6585,7262),5⟩,⟨(6591,7203),2⟩,⟨(6602,6978),14⟩,⟨(6612,7243),13⟩,⟨(6618,7184),7⟩,⟨(6621,6951),8⟩,⟨(6639,7224),7⟩,⟨(6645,7165),12⟩,⟨(6651,7106),6⟩,⟨(6661,6972),10⟩]
theorem partReport48 : part48.map reportedSlots = reported48 := by decide +kernel
def reported49 : List SlotGroup := [⟨(6666,7205),4⟩,⟨(6672,7146),22⟩,⟨(6678,7087),11⟩,⟨(6680,6945),12⟩,⟨(6693,7186),4⟩,⟨(6699,6918),13⟩,⟨(6699,7127),20⟩,⟨(6705,7068),16⟩,⟨(6711,7009),2⟩,⟨(6718,6891),8⟩,⟨(6720,6966),1⟩,⟨(6720,7167),4⟩,⟨(6726,7108),12⟩,⟨(6732,7049),23⟩,⟨(6738,6990),21⟩,⟨(6739,6939),15⟩,⟨(6744,6931),1⟩]
theorem partReport49 : part49.map reportedSlots = reported49 := by decide +kernel
def reported50 : List SlotGroup := [⟨(6753,7089),15⟩,⟨(6758,6912),27⟩,⟨(6759,7030),22⟩,⟨(6765,6971),27⟩,⟨(6771,6912),7⟩,⟨(6777,6885),23⟩,⟨(6780,7070),5⟩,⟨(6786,7011),19⟩,⟨(6792,6952),39⟩]
theorem partReport50 : part50.map reportedSlots = reported50 := by decide +kernel
def reported51 : List SlotGroup := [⟨(6796,6858),23⟩,⟨(6798,6893),9⟩,⟨(6813,6992),17⟩,⟨(6815,6831),5⟩,⟨(6817,6906),1⟩,⟨(6819,6933),29⟩,⟨(6825,6874),25⟩,⟨(6836,6879),23⟩,⟨(6840,6973),1⟩,⟨(6846,6914),14⟩,⟨(6852,6855),31⟩,⟨(6873,6895),4⟩,⟨(6876,6900),1⟩,⟨(6929,7695),1⟩,⟨(6967,7641),1⟩,⟨(7045,7608),1⟩,⟨(7104,7602),3⟩,⟨(7123,7575),1⟩,⟨(7128,7821),2⟩,⟨(7155,7802),1⟩,⟨(7176,7842),1⟩,⟨(7182,7569),2⟩,⟨(7201,7542),2⟩,⟨(7220,7515),1⟩]
theorem partReport51 : part51.map reportedSlots = reported51 := by decide +kernel
def reported52 : List SlotGroup := [⟨(7236,7745),3⟩,⟨(7239,7488),2⟩,⟨(7260,7536),1⟩,⟨(7275,7608),1⟩,⟨(7279,7509),1⟩,⟨(7296,7648),1⟩,⟨(7298,7482),4⟩,⟨(7302,7589),4⟩,⟨(7317,7455),4⟩,⟨(7317,7688),2⟩,⟨(7323,7629),1⟩,⟨(7329,7570),3⟩,⟨(7336,7428),1⟩,⟨(7338,7503),1⟩,⟨(7344,7669),1⟩,⟨(7356,7551),3⟩,⟨(7357,7476),2⟩,⟨(7376,7449),2⟩,⟨(7377,7591),3⟩,⟨(7383,7532),3⟩,⟨(7395,7422),1⟩,⟨(7404,7572),1⟩,⟨(7410,7513),1⟩,⟨(7416,7454),2⟩,⟨(7435,7443),4⟩]
theorem partReport52 : part52.map reportedSlots = reported52 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20 ++ reported21 ++ reported22 ++ reported23 ++ reported24 ++ reported25 ++ reported26 ++ reported27 ++ reported28 ++ reported29 ++ reported30 ++ reported31 ++ reported32 ++ reported33 ++ reported34 ++ reported35 ++ reported36 ++ reported37 ++ reported38 ++ reported39 ++ reported40 ++ reported41 ++ reported42 ++ reported43 ++ reported44 ++ reported45 ++ reported46 ++ reported47 ++ reported48 ++ reported49 ++ reported50 ++ reported51 ++ reported52
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20,partReport21,partReport22,partReport23,partReport24,partReport25,partReport26,partReport27,partReport28,partReport29,partReport30,partReport31,partReport32,partReport33,partReport34,partReport35,partReport36,partReport37,partReport38,partReport39,partReport40,partReport41,partReport42,partReport43,partReport44,partReport45,partReport46,partReport47,partReport48,partReport49,partReport50,partReport51,partReport52]
theorem source_report : report = MovingHistogram.lookup 2841 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2841 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2797
