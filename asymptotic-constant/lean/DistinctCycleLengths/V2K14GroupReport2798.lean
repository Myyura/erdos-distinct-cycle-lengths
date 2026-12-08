module
public import DistinctCycleLengths.V2K14GroupEvidence2798
public import DistinctCycleLengths.V2RawReportedSlots
public import DistinctCycleLengths.V2K14MovingHistogram

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2798
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2K14.Ledger

def reported0 : List SlotGroup := [⟨(1084,1194),3⟩,⟨(1101,1136),2⟩,⟨(1102,1104),1⟩,⟨(1127,1146),1⟩,⟨(1644,1701),3⟩,⟨(1647,1755),1⟩,⟨(1650,1721),1⟩,⟨(1669,1743),1⟩,⟨(1678,1698),5⟩,⟨(1695,1712),1⟩,⟨(2186,2298),2⟩,⟨(2195,2253),1⟩,⟨(2199,2306),1⟩,⟨(2220,2295),6⟩,⟨(2229,2250),5⟩,⟨(2244,2297),2⟩,⟨(2247,2263),6⟩,⟨(2254,2292),1⟩,⟨(2719,2940),1⟩,⟨(2728,2895),1⟩,⟨(2745,2925),2⟩,⟨(2746,2805),1⟩,⟨(2751,2857),1⟩,⟨(2754,2823),3⟩,⟨(2757,2789),1⟩,⟨(2762,2892),3⟩,⟨(2771,2847),19⟩,⟨(2780,2802),4⟩,⟨(2799,2814),8⟩,⟨(2805,2844),12⟩,⟨(2839,2841),1⟩,⟨(3261,3537),1⟩,⟨(3279,3447),2⟩,⟨(3288,3402),1⟩,⟨(3297,3357),1⟩,⟨(3303,3408),2⟩,⟨(3304,3489),3⟩,⟨(3306,3374),3⟩,⟨(3309,3340),1⟩,⟨(3313,3444),15⟩,⟨(3322,3399),11⟩,⟨(3331,3354),10⟩,⟨(3338,3486),1⟩,⟨(3345,3433),11⟩,⟨(3347,3441),5⟩,⟨(3348,3399),18⟩]
theorem partReport0 : part0.map reportedSlots = reported0 := by decide +kernel
def reported1 : List SlotGroup := [⟨(3351,3365),25⟩,⟨(3356,3396),21⟩,⟨(3381,3438),1⟩,⟨(3390,3393),7⟩,⟨(3794,4179),1⟩,⟨(3812,4089),1⟩,⟨(3846,4086),6⟩,⟨(3848,3909),1⟩,⟨(3852,3993),6⟩,⟨(3855,4041),14⟩,⟨(3858,3925),2⟩,⟨(3861,3891),1⟩,⟨(3864,3996),17⟩,⟨(3873,3951),21⟩,⟨(3880,4083),1⟩,⟨(3882,3906),10⟩,⟨(3889,4038),18⟩,⟨(3894,4018),3⟩,⟨(3897,3984),43⟩]
theorem partReport1 : part1.map reportedSlots = reported1 := by decide +kernel
def reported2 : List SlotGroup := [⟨(3898,3993),54⟩,⟨(3900,3950),49⟩,⟨(3903,3916),23⟩,⟨(3907,3948),71⟩]
theorem partReport2 : part2.map reportedSlots = reported2 := by decide +kernel
def reported3 : List SlotGroup := [⟨(3932,3990),16⟩,⟨(3941,3945),85⟩,⟨(3942,3975),19⟩,⟨(3966,3987),2⟩,⟨(4354,4686),1⟩,⟨(4363,4641),1⟩,⟨(4372,4596),2⟩,⟨(4381,4551),2⟩,⟨(4388,4683),5⟩,⟨(4397,4638),6⟩,⟨(4398,4612),3⟩,⟨(4401,4578),1⟩,⟨(4404,4544),3⟩,⟨(4406,4593),18⟩,⟨(4407,4510),1⟩,⟨(4413,4442),1⟩,⟨(4415,4548),28⟩,⟨(4422,4680),3⟩]
theorem partReport3 : part3.map reportedSlots = reported3 := by decide +kernel
def reported4 : List SlotGroup := [⟨(4424,4503),20⟩,⟨(4431,4635),14⟩,⟨(4433,4458),7⟩,⟨(4440,4590),51⟩,⟨(4446,4569),25⟩,⟨(4449,4535),48⟩]
theorem partReport4 : part4.map reportedSlots = reported4 := by decide +kernel
def reported5 : List SlotGroup := [⟨(4449,4545),79⟩,⟨(4452,4501),35⟩,⟨(4455,4467),15⟩,⟨(4458,4500),67⟩,⟨(4465,4632),1⟩]
theorem partReport5 : part5.map reportedSlots = reported5 := by decide +kernel
def reported6 : List SlotGroup := [⟨(4474,4587),28⟩,⟨(4483,4542),110⟩,⟨(4488,4594),1⟩,⟨(4491,4560),26⟩]
theorem partReport6 : part6.map reportedSlots = reported6 := by decide +kernel
def reported7 : List SlotGroup := [⟨(4492,4497),160⟩]
theorem partReport7 : part7.map reportedSlots = reported7 := by decide +kernel
def reported8 : List SlotGroup := [⟨(4494,4526),148⟩,⟨(4508,4584),4⟩,⟨(4517,4539),45⟩,⟨(4905,5238),1⟩,⟨(4914,5193),1⟩,⟨(4923,5148),1⟩]
theorem partReport8 : part8.map reportedSlots = reported8 := by decide +kernel
def reported9 : List SlotGroup := [⟨(4930,5280),2⟩,⟨(4932,5103),2⟩,⟨(4939,5235),4⟩,⟨(4941,5058),2⟩,⟨(4948,5190),13⟩,⟨(4950,5163),3⟩,⟨(4956,5095),4⟩,⟨(4957,5145),21⟩,⟨(4959,5061),4⟩,⟨(4964,5277),1⟩,⟨(4965,4993),3⟩,⟨(4966,5100),21⟩,⟨(4973,5232),6⟩,⟨(4975,5055),9⟩,⟨(4982,5187),28⟩,⟨(4984,5010),7⟩]
theorem partReport9 : part9.map reportedSlots = reported9 := by decide +kernel
def reported10 : List SlotGroup := [⟨(4991,5142),81⟩,⟨(4992,5188),1⟩,⟨(4995,5154),19⟩,⟨(4998,5120),41⟩]
theorem partReport10 : part10.map reportedSlots = reported10 := by decide +kernel
def reported11 : List SlotGroup := [⟨(5000,5097),96⟩,⟨(5001,5086),36⟩,⟨(5004,5052),30⟩,⟨(5007,5018),17⟩]
theorem partReport11 : part11.map reportedSlots = reported11 := by decide +kernel
def reported12 : List SlotGroup := [⟨(5009,5052),36⟩,⟨(5016,5184),19⟩,⟨(5025,5139),95⟩]
theorem partReport12 : part12.map reportedSlots = reported12 := by decide +kernel
def reported13 : List SlotGroup := [⟨(5034,5094),200⟩]
theorem partReport13 : part13.map reportedSlots = reported13 := by decide +kernel
def reported14 : List SlotGroup := [⟨(5040,5145),38⟩,⟨(5043,5049),106⟩]
theorem partReport14 : part14.map reportedSlots = reported14 := by decide +kernel
def reported15 : List SlotGroup := [⟨(5043,5111),115⟩]
theorem partReport15 : part15.map reportedSlots = reported15 := by decide +kernel
def reported16 : List SlotGroup := [⟨(5046,5077),148⟩,⟨(5050,5181),3⟩,⟨(5059,5136),41⟩]
theorem partReport16 : part16.map reportedSlots = reported16 := by decide +kernel
def reported17 : List SlotGroup := [⟨(5068,5091),155⟩,⟨(5085,5136),4⟩]
theorem partReport17 : part17.map reportedSlots = reported17 := by decide +kernel
def reported18 : List SlotGroup := [⟨(5088,5102),49⟩,⟨(5456,5790),1⟩,⟨(5474,5700),1⟩,⟨(5481,5832),5⟩,⟨(5490,5787),2⟩,⟨(5492,5610),1⟩,⟨(5496,5782),1⟩,⟨(5499,5742),18⟩,⟨(5501,5565),2⟩,⟨(5502,5714),1⟩,⟨(5505,5680),2⟩,⟨(5508,5697),24⟩,⟨(5511,5612),1⟩,⟨(5517,5652),14⟩,⟨(5524,5784),10⟩,⟨(5526,5607),7⟩,⟨(5533,5739),50⟩,⟨(5535,5562),4⟩]
theorem partReport18 : part18.map reportedSlots = reported18 := by decide +kernel
def reported19 : List SlotGroup := [⟨(5542,5694),84⟩,⟨(5544,5739),3⟩,⟨(5547,5705),13⟩,⟨(5550,5671),22⟩]
theorem partReport19 : part19.map reportedSlots = reported19 := by decide +kernel
def reported20 : List SlotGroup := [⟨(5551,5649),88⟩,⟨(5553,5637),19⟩,⟨(5556,5603),29⟩,⟨(5558,5781),8⟩,⟨(5559,5569),9⟩,⟨(5560,5604),44⟩]
theorem partReport20 : part20.map reportedSlots = reported20 := by decide +kernel
def reported21 : List SlotGroup := [⟨(5567,5736),49⟩]
theorem partReport21 : part21.map reportedSlots = reported21 := by decide +kernel
def reported22 : List SlotGroup := [⟨(5576,5691),153⟩]
theorem partReport22 : part22.map reportedSlots = reported22 := by decide +kernel
def reported23 : List SlotGroup := [⟨(5585,5646),145⟩,⟨(5589,5730),12⟩]
theorem partReport23 : part23.map reportedSlots = reported23 := by decide +kernel
def reported24 : List SlotGroup := [⟨(5592,5696),65⟩,⟨(5592,5778),3⟩,⟨(5594,5601),85⟩]
theorem partReport24 : part24.map reportedSlots = reported24 := by decide +kernel
def reported25 : List SlotGroup := [⟨(5595,5662),93⟩]
theorem partReport25 : part25.map reportedSlots = reported25 := by decide +kernel
def reported26 : List SlotGroup := [⟨(5598,5628),114⟩,⟨(5601,5733),16⟩]
theorem partReport26 : part26.map reportedSlots = reported26 := by decide +kernel
def reported27 : List SlotGroup := [⟨(5610,5688),96⟩]
theorem partReport27 : part27.map reportedSlots = reported27 := by decide +kernel
def reported28 : List SlotGroup := [⟨(5619,5643),172⟩,⟨(5634,5721),1⟩]
theorem partReport28 : part28.map reportedSlots = reported28 := by decide +kernel
def reported29 : List SlotGroup := [⟨(5637,5687),39⟩,⟨(5640,5653),128⟩,⟨(5644,5685),32⟩]
theorem partReport29 : part29.map reportedSlots = reported29 := by decide +kernel
def reported30 : List SlotGroup := [⟨(5678,5682),4⟩,⟨(5989,6432),1⟩,⟨(6007,6342),2⟩,⟨(6016,6297),1⟩,⟨(6032,6384),1⟩,⟨(6041,6339),5⟩,⟨(6050,6294),14⟩,⟨(6051,6299),2⟩,⟨(6054,6265),1⟩,⟨(6057,6231),1⟩,⟨(6059,6249),5⟩,⟨(6061,6072),1⟩,⟨(6063,6163),3⟩,⟨(6066,6129),1⟩,⟨(6066,6381),1⟩,⟨(6068,6204),14⟩,⟨(6075,6336),19⟩,⟨(6077,6159),2⟩,⟨(6084,6291),65⟩,⟨(6086,6114),1⟩,⟨(6093,6246),54⟩]
theorem partReport30 : part30.map reportedSlots = reported30 := by decide +kernel
def reported31 : List SlotGroup := [⟨(6093,6324),3⟩,⟨(6096,6290),6⟩,⟨(6099,6256),18⟩,⟨(6100,6378),2⟩,⟨(6102,6201),52⟩,⟨(6102,6222),10⟩,⟨(6105,6188),20⟩,⟨(6108,6154),14⟩,⟨(6109,6333),25⟩,⟨(6111,6120),8⟩,⟨(6111,6156),21⟩]
theorem partReport31 : part31.map reportedSlots = reported31 := by decide +kernel
def reported32 : List SlotGroup := [⟨(6118,6288),82⟩,⟨(6127,6243),111⟩]
theorem partReport32 : part32.map reportedSlots = reported32 := by decide +kernel
def reported33 : List SlotGroup := [⟨(6136,6198),96⟩,⟨(6138,6315),4⟩,⟨(6141,6281),18⟩,⟨(6143,6330),2⟩,⟨(6144,6247),36⟩]
theorem partReport33 : part33.map reportedSlots = reported33 := by decide +kernel
def reported34 : List SlotGroup := [⟨(6145,6153),54⟩,⟨(6147,6213),41⟩,⟨(6150,6179),69⟩]
theorem partReport34 : part34.map reportedSlots = reported34 := by decide +kernel
def reported35 : List SlotGroup := [⟨(6152,6285),46⟩,⟨(6161,6240),81⟩]
theorem partReport35 : part35.map reportedSlots = reported35 := by decide +kernel
def reported36 : List SlotGroup := [⟨(6170,6195),97⟩,⟨(6183,6306),2⟩,⟨(6186,6272),14⟩,⟨(6186,6282),12⟩,⟨(6189,6238),47⟩]
theorem partReport36 : part36.map reportedSlots = reported36 := by decide +kernel
def reported37 : List SlotGroup := [⟨(6192,6204),73⟩,⟨(6195,6237),51⟩,⟨(6220,6279),2⟩,⟨(6229,6234),17⟩,⟨(6583,6936),2⟩,⟨(6592,6891),2⟩,⟨(6601,6846),2⟩,⟨(6603,6850),3⟩,⟨(6610,6801),2⟩,⟨(6612,6748),1⟩,⟨(6617,6933),7⟩,⟨(6619,6756),2⟩,⟨(6626,6888),20⟩,⟨(6628,6711),2⟩,⟨(6635,6843),12⟩,⟨(6637,6666),1⟩]
theorem partReport37 : part37.map reportedSlots = reported37 := by decide +kernel
def reported38 : List SlotGroup := [⟨(6644,6798),17⟩,⟨(6645,6875),8⟩,⟨(6648,6841),8⟩,⟨(6651,6807),8⟩,⟨(6651,6930),2⟩,⟨(6653,6753),8⟩,⟨(6654,6773),8⟩,⟨(6657,6739),5⟩,⟨(6660,6705),4⟩,⟨(6660,6885),22⟩,⟨(6662,6708),5⟩,⟨(6663,6671),5⟩,⟨(6669,6840),20⟩,⟨(6678,6795),39⟩,⟨(6685,6927),1⟩,⟨(6687,6750),16⟩,⟨(6690,6866),4⟩,⟨(6693,6832),7⟩]
theorem partReport38 : part38.map reportedSlots = reported38 := by decide +kernel
def reported39 : List SlotGroup := [⟨(6694,6882),14⟩,⟨(6696,6705),7⟩,⟨(6696,6798),21⟩,⟨(6699,6764),17⟩,⟨(6702,6730),21⟩,⟨(6703,6837),21⟩,⟨(6712,6792),30⟩,⟨(6721,6747),26⟩,⟨(6728,6879),4⟩,⟨(6735,6857),6⟩,⟨(6737,6834),17⟩,⟨(6738,6823),13⟩]
theorem partReport39 : part39.map reportedSlots = reported39 := by decide +kernel
def reported40 : List SlotGroup := [⟨(6741,6789),12⟩,⟨(6744,6755),25⟩,⟨(6746,6789),26⟩,⟨(6771,6831),2⟩,⟨(6780,6786),12⟩,⟨(6783,6814),3⟩,⟨(7125,7533),1⟩,⟨(7134,7488),1⟩,⟨(7143,7443),1⟩,⟨(7149,7469),3⟩,⟨(7168,7485),1⟩,⟨(7170,7231),1⟩,⟨(7177,7440),1⟩,⟨(7179,7263),1⟩,⟨(7186,7395),2⟩,⟨(7195,7350),1⟩,⟨(7197,7426),1⟩,⟨(7203,7358),2⟩,⟨(7204,7305),1⟩,⟨(7209,7290),1⟩,⟨(7211,7437),2⟩,⟨(7212,7256),1⟩,⟨(7229,7347),2⟩,⟨(7236,7479),2⟩,⟨(7238,7302),2⟩,⟨(7239,7451),3⟩,⟨(7242,7417),2⟩,⟨(7245,7383),1⟩,⟨(7245,7434),3⟩,⟨(7248,7349),5⟩,⟨(7251,7315),1⟩,⟨(7254,7281),2⟩,⟨(7254,7389),4⟩,⟨(7263,7344),4⟩,⟨(7279,7431),1⟩,⟨(7288,7386),2⟩,⟨(7290,7374),1⟩,⟨(7296,7306),5⟩,⟨(7297,7341),3⟩,⟨(7331,7338),6⟩,⟨(7332,7399),1⟩,⟨(7335,7365),1⟩]
theorem partReport40 : part40.map reportedSlots = reported40 := by decide +kernel
def report := reported0 ++ reported1 ++ reported2 ++ reported3 ++ reported4 ++ reported5 ++ reported6 ++ reported7 ++ reported8 ++ reported9 ++ reported10 ++ reported11 ++ reported12 ++ reported13 ++ reported14 ++ reported15 ++ reported16 ++ reported17 ++ reported18 ++ reported19 ++ reported20 ++ reported21 ++ reported22 ++ reported23 ++ reported24 ++ reported25 ++ reported26 ++ reported27 ++ reported28 ++ reported29 ++ reported30 ++ reported31 ++ reported32 ++ reported33 ++ reported34 ++ reported35 ++ reported36 ++ reported37 ++ reported38 ++ reported39 ++ reported40
theorem compressed_report : groups.map reportedSlots = report := by
  simp only [groups,report,List.map_append,partReport0,partReport1,partReport2,partReport3,partReport4,partReport5,partReport6,partReport7,partReport8,partReport9,partReport10,partReport11,partReport12,partReport13,partReport14,partReport15,partReport16,partReport17,partReport18,partReport19,partReport20,partReport21,partReport22,partReport23,partReport24,partReport25,partReport26,partReport27,partReport28,partReport29,partReport30,partReport31,partReport32,partReport33,partReport34,partReport35,partReport36,partReport37,partReport38,partReport39,partReport40]
theorem source_report : report = MovingHistogram.lookup 2842 := by decide +kernel
theorem catalogue_report : groups.map reportedSlots = MovingHistogram.lookup 2842 :=
  compressed_report.trans source_report

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2798
