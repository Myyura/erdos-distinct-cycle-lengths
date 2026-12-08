module
public import DistinctCycleLengths.V2K14GroupEvidence2887
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2887
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1109,1132),1⟩,⟨(1117,1118),2⟩,⟨(1136,1162),1⟩,⟨(1144,1166),1⟩,⟨(1151,1153),1⟩,⟨(1646,1681),3⟩,⟨(1655,1666),1⟩,⟨(1681,1715),1⟩,⟨(1685,1699),2⟩,⟨(1690,1700),2⟩,⟨(1704,1743),1⟩,⟨(1719,1734),1⟩,⟨(1725,1734),1⟩,⟨(2183,2230),1⟩,⟨(2218,2264),2⟩,⟨(2227,2249),5⟩,⟨(2234,2236),2⟩,⟨(2253,2298),2⟩,⟨(2262,2283),7⟩,⟨(2268,2271),6⟩,⟨(2720,2779),2⟩,⟨(2729,2764),3⟩,⟨(2764,2798),3⟩,⟨(2799,2832),6⟩,⟨(2802,2817),1⟩,⟨(2808,2817),7⟩,⟨(2825,2881),1⟩,⟨(2834,2866),10⟩,⟨(2836,2852),7⟩,⟨(2843,2851),15⟩,⟨(2869,2900),1⟩,⟨(2870,2887),3⟩,⟨(2878,2885),1⟩,⟨(3222,3294),1⟩,⟨(3266,3313),1⟩,⟨(3292,3362),1⟩,⟨(3301,3347),6⟩,⟨(3310,3332),1⟩,⟨(3327,3396),1⟩,⟨(3336,3381),24⟩,⟨(3345,3366),21⟩,⟨(3371,3415),13⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3380,3400),39⟩,⟨(3385,3389),20⟩,⟨(3389,3442),1⟩,⟨(3397,3464),1⟩,⟨(3404,3433),6⟩,⟨(3406,3449),9⟩,⟨(3415,3434),15⟩,⟨(3419,3424),20⟩,⟨(3423,3477),2⟩,⟨(3438,3468),1⟩,⟨(3441,3483),1⟩,⟨(3450,3468),3⟩,⟨(3453,3459),1⟩,⟨(3759,3843),1⟩,⟨(3829,3911),2⟩,⟨(3838,3896),12⟩,⟨(3847,3881),1⟩,⟨(3864,3945),1⟩,⟨(3873,3930),25⟩,⟨(3882,3915),31⟩,⟨(3891,3900),2⟩,⟨(3899,3979),1⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3908,3964),34⟩,⟨(3917,3949),79⟩,⟨(3926,3934),27⟩,⟨(3934,4013),1⟩,⟨(3938,3979),2⟩,⟨(3943,3998),22⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3952,3983),74⟩,⟨(3953,3970),12⟩,⟨(3961,3968),70⟩,⟨(3969,4047),1⟩,⟨(3972,4014),7⟩,⟨(3978,4032),5⟩,⟨(3987,4005),20⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(3987,4017),27⟩,⟨(3991,4058),1⟩,⟨(3996,4002),27⟩,⟨(4013,4066),1⟩,⟨(4021,4040),5⟩,⟨(4022,4051),1⟩,⟨(4031,4036),1⟩,⟨(4366,4460),1⟩,⟨(4375,4445),12⟩,⟨(4384,4430),2⟩,⟨(4401,4494),1⟩,⟨(4410,4479),34⟩,⟨(4419,4464),35⟩,⟨(4428,4449),1⟩,⟨(4436,4528),2⟩,⟨(4445,4513),36⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4454,4498),114⟩,⟨(4463,4483),40⟩,⟨(4468,4472),3⟩,⟨(4471,4562),2⟩,⟨(4480,4547),27⟩,⟨(4487,4516),2⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4489,4532),142⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4498,4517),118⟩,⟨(4502,4507),16⟩,⟨(4506,4596),1⟩,⟨(4515,4581),18⟩,⟨(4521,4551),16⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(4524,4566),93⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(4533,4551),114⟩,⟨(4536,4542),50⟩,⟨(4540,4595),7⟩,⟨(4544,4648),1⟩,⟨(4550,4615),8⟩,⟨(4555,4586),12⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(4559,4600),29⟩,⟨(4568,4585),31⟩,⟨(4570,4577),29⟩,⟨(4574,4630),2⟩,⟨(4585,4649),2⟩,⟨(4594,4634),2⟩,⟨(4603,4619),4⟩,⟨(4903,5009),1⟩,⟨(4912,4994),5⟩,⟨(4921,4979),1⟩,⟨(4938,5043),2⟩,⟨(4947,5028),23⟩,⟨(4956,5013),24⟩,⟨(4965,4998),1⟩,⟨(4973,5077),1⟩,⟨(4982,5062),34⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(4991,5047),109⟩,⟨(5000,5032),34⟩,⟨(5009,5017),1⟩,⟨(5017,5096),27⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5026,5081),163⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5035,5066),156⟩,⟨(5036,5053),1⟩,⟨(5043,5145),1⟩,⟨(5044,5051),26⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5052,5130),25⟩,⟨(5055,5097),1⟩,⟨(5061,5115),137⟩,⟨(5070,5088),12⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5070,5100),200⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5079,5085),98⟩,⟨(5087,5164),14⟩,⟨(5089,5132),8⟩,⟨(5096,5149),65⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5104,5123),31⟩,⟨(5105,5134),105⟩,⟨(5108,5176),3⟩,⟨(5113,5213),1⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5114,5119),91⟩,⟨(5122,5198),5⟩,⟨(5123,5167),7⟩,⟨(5131,5183),18⟩,⟨(5138,5158),19⟩,⟨(5140,5168),29⟩,⟨(5142,5211),2⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(5149,5153),31⟩,⟨(5157,5232),1⟩,⟨(5172,5193),4⟩,⟨(5175,5202),2⟩,⟨(5184,5187),3⟩,⟨(5449,5543),1⟩,⟨(5484,5577),10⟩,⟨(5493,5562),15⟩,⟨(5502,5547),2⟩,⟨(5519,5611),19⟩,⟨(5528,5596),67⟩,⟨(5537,5581),25⟩,⟨(5545,5660),1⟩,⟨(5546,5566),2⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(5554,5645),24⟩,⟨(5563,5630),116⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def reported21 : List SlotGroup := [⟨(5572,5615),115⟩,⟨(5580,5694),2⟩,⟨(5581,5600),16⟩,⟨(5585,5590),1⟩,⟨(5589,5679),13⟩]
theorem partReport21 : part21.map reportedSlots = reported21 := by decide +kernel
def reported22 : List SlotGroup := [⟨(5598,5664),104⟩]
theorem partReport22 : part22.map reportedSlots = reported22 := by decide +kernel
def reported23 : List SlotGroup := [⟨(5607,5649),190⟩]
theorem partReport23 : part23.map reportedSlots = reported23 := by decide +kernel
def reported24 : List SlotGroup := [⟨(5616,5634),98⟩,⟨(5619,5625),19⟩,⟨(5624,5713),23⟩]
theorem partReport24 : part24.map reportedSlots = reported24 := by decide +kernel
def reported25 : List SlotGroup := [⟨(5633,5698),86⟩,⟨(5638,5669),10⟩]
theorem partReport25 : part25.map reportedSlots = reported25 := by decide +kernel
def reported26 : List SlotGroup := [⟨(5642,5683),181⟩,⟨(5642,5722),2⟩]
theorem partReport26 : part26.map reportedSlots = reported26 := by decide +kernel
def reported27 : List SlotGroup := [⟨(5651,5668),188⟩]
theorem partReport27 : part27.map reportedSlots = reported27 := by decide +kernel
def reported28 : List SlotGroup := [⟨(5653,5660),67⟩,⟨(5659,5747),11⟩,⟨(5668,5732),34⟩,⟨(5672,5704),23⟩]
theorem partReport28 : part28.map reportedSlots = reported28 := by decide +kernel
def reported29 : List SlotGroup := [⟨(5677,5717),94⟩,⟨(5685,5796),1⟩]
theorem partReport29 : part29.map reportedSlots = reported29 := by decide +kernel
def reported30 : List SlotGroup := [⟨(5686,5702),135⟩]
theorem partReport30 : part30.map reportedSlots = reported30 := by decide +kernel
def reported31 : List SlotGroup := [⟨(5687,5695),77⟩,⟨(5691,5748),3⟩,⟨(5694,5781),4⟩,⟨(5703,5766),10⟩,⟨(5706,5739),13⟩,⟨(5712,5751),22⟩,⟨(5721,5730),29⟩,⟨(5721,5736),30⟩,⟨(5729,5815),1⟩,⟨(5740,5774),2⟩,⟨(5747,5785),3⟩,⟨(5756,5770),1⟩,⟨(5977,6107),1⟩,⟨(5986,6092),1⟩,⟨(5995,6077),1⟩]
theorem partReport31 : part31.map reportedSlots = reported31 := by decide +kernel
def reported32 : List SlotGroup := [⟨(6021,6126),10⟩,⟨(6030,6111),6⟩,⟨(6039,6096),2⟩,⟨(6047,6175),1⟩,⟨(6056,6160),12⟩,⟨(6065,6145),27⟩,⟨(6074,6130),11⟩,⟨(6091,6194),9⟩,⟨(6100,6179),46⟩,⟨(6109,6164),47⟩,⟨(6118,6149),11⟩,⟨(6126,6228),18⟩]
theorem partReport32 : part32.map reportedSlots = reported32 := by decide +kernel
def reported33 : List SlotGroup := [⟨(6135,6213),64⟩,⟨(6144,6198),101⟩,⟨(6153,6171),2⟩]
theorem partReport33 : part33.map reportedSlots = reported33 := by decide +kernel
def reported34 : List SlotGroup := [⟨(6153,6183),61⟩,⟨(6161,6262),20⟩,⟨(6162,6168),13⟩,⟨(6170,6247),38⟩]
theorem partReport34 : part34.map reportedSlots = reported34 := by decide +kernel
def reported35 : List SlotGroup := [⟨(6179,6232),107⟩,⟨(6187,6206),16⟩,⟨(6187,6311),2⟩]
theorem partReport35 : part35.map reportedSlots = reported35 := by decide +kernel
def reported36 : List SlotGroup := [⟨(6188,6217),105⟩,⟨(6196,6296),11⟩,⟨(6197,6202),44⟩,⟨(6205,6281),38⟩]
theorem partReport36 : part36.map reportedSlots = reported36 := by decide +kernel
def reported37 : List SlotGroup := [⟨(6206,6250),5⟩,⟨(6214,6266),88⟩,⟨(6221,6241),25⟩]
theorem partReport37 : part37.map reportedSlots = reported37 := by decide +kernel
def reported38 : List SlotGroup := [⟨(6223,6251),117⟩,⟨(6225,6294),1⟩,⟨(6231,6330),11⟩]
theorem partReport38 : part38.map reportedSlots = reported38 := by decide +kernel
def reported39 : List SlotGroup := [⟨(6232,6236),78⟩,⟨(6240,6285),6⟩,⟨(6240,6315),25⟩,⟨(6249,6300),45⟩,⟨(6255,6276),45⟩]
theorem partReport39 : part39.map reportedSlots = reported39 := by decide +kernel
def reported40 : List SlotGroup := [⟨(6258,6285),85⟩,⟨(6259,6329),2⟩,⟨(6266,6364),5⟩,⟨(6267,6270),77⟩,⟨(6274,6320),6⟩,⟨(6275,6349),2⟩,⟨(6284,6334),13⟩]
theorem partReport40 : part40.map reportedSlots = reported40 := by decide +kernel
def reported41 : List SlotGroup := [⟨(6289,6311),22⟩,⟨(6292,6413),1⟩,⟨(6293,6319),17⟩,⟨(6302,6304),26⟩,⟨(6310,6383),1⟩,⟨(6323,6346),1⟩,⟨(6337,6338),3⟩,⟨(6523,6641),1⟩,⟨(6549,6690),2⟩,⟨(6558,6675),3⟩,⟨(6567,6660),4⟩,⟨(6576,6645),1⟩,⟨(6593,6709),2⟩,⟨(6602,6694),5⟩,⟨(6611,6679),1⟩,⟨(6628,6743),5⟩,⟨(6637,6728),13⟩,⟨(6646,6713),15⟩,⟨(6654,6792),1⟩,⟨(6655,6698),6⟩,⟨(6663,6777),7⟩,⟨(6664,6683),2⟩,⟨(6672,6762),13⟩,⟨(6681,6747),31⟩,⟨(6690,6732),17⟩]
theorem partReport41 : part41.map reportedSlots = reported41 := by decide +kernel
def reported42 : List SlotGroup := [⟨(6698,6811),9⟩,⟨(6699,6717),6⟩,⟨(6707,6796),10⟩,⟨(6716,6781),36⟩,⟨(6725,6766),27⟩,⟨(6733,6845),6⟩,⟨(6734,6751),12⟩,⟨(6736,6743),5⟩,⟨(6740,6796),1⟩,⟨(6742,6830),17⟩,⟨(6751,6815),25⟩,⟨(6755,6787),3⟩,⟨(6759,6894),1⟩,⟨(6760,6800),33⟩,⟨(6768,6879),2⟩]
theorem partReport42 : part42.map reportedSlots = reported42 := by decide +kernel
def reported43 : List SlotGroup := [⟨(6769,6785),22⟩,⟨(6770,6778),12⟩,⟨(6774,6831),4⟩,⟨(6777,6864),12⟩,⟨(6786,6849),13⟩,⟨(6789,6822),9⟩,⟨(6795,6834),31⟩,⟨(6803,6913),4⟩,⟨(6804,6813),22⟩,⟨(6804,6819),20⟩,⟨(6812,6898),5⟩,⟨(6821,6883),16⟩,⟨(6823,6857),13⟩]
theorem partReport43 : part43.map reportedSlots = reported43 := by decide +kernel
def reported44 : List SlotGroup := [⟨(6830,6868),18⟩,⟨(6838,6848),16⟩,⟨(6838,6947),1⟩,⟨(6839,6853),17⟩,⟨(6847,6932),2⟩,⟨(6856,6917),4⟩,⟨(6857,6892),7⟩,⟨(6865,6902),4⟩,⟨(6872,6883),4⟩,⟨(6874,6887),7⟩,⟨(6882,6966),1⟩,⟨(6891,6927),1⟩,⟨(6900,6936),2⟩,⟨(7051,7205),1⟩,⟨(7060,7190),1⟩,⟨(7069,7175),1⟩,⟨(7130,7258),1⟩,⟨(7148,7228),1⟩,⟨(7156,7307),1⟩,⟨(7174,7277),1⟩,⟨(7227,7281),2⟩,⟨(7235,7360),1⟩,⟨(7244,7345),1⟩,⟨(7253,7330),4⟩,⟨(7261,7409),1⟩,⟨(7262,7315),1⟩,⟨(7271,7300),1⟩,⟨(7279,7379),1⟩,⟨(7288,7364),1⟩,⟨(7304,7324),1⟩,⟨(7306,7334),6⟩,⟨(7314,7413),2⟩,⟨(7315,7319),2⟩,⟨(7323,7368),1⟩,⟨(7332,7383),8⟩,⟨(7340,7462),2⟩,⟨(7341,7368),1⟩,⟨(7349,7447),1⟩,⟨(7357,7403),2⟩,⟨(7358,7432),1⟩,⟨(7366,7511),1⟩,⟨(7367,7417),1⟩,⟨(7372,7394),3⟩,⟨(7376,7402),1⟩,⟨(7376,7447),1⟩,⟨(7385,7387),2⟩,⟨(7411,7436),2⟩,⟨(7419,7515),1⟩,⟨(7420,7421),1⟩,⟨(7425,7473),1⟩,⟨(7437,7485),2⟩,⟨(7489,7490),1⟩]
theorem partReport44 : part44.map reportedSlots = reported44 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20 ++ reported21 ++ reported22 ++ reported23 ++ reported24 ++ reported25 ++ reported26 ++ reported27 ++ reported28 ++ reported29 ++ reported30 ++ reported31 ++ reported32 ++ reported33 ++ reported34 ++ reported35 ++ reported36 ++ reported37 ++ reported38 ++ reported39 ++ reported40 ++ reported41 ++ reported42 ++ reported43 ++ reported44
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20,partReport21,partReport22,partReport23,partReport24,partReport25,partReport26,partReport27,partReport28,partReport29,partReport30,partReport31,partReport32,partReport33,partReport34,partReport35,partReport36,partReport37,partReport38,partReport39,partReport40,partReport41,partReport42,partReport43,partReport44]
theorem source_report : report = MovingHistogram.lookup 2931 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2931 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2887
