/-
Ratio limits for the A294532–A294565 guide (OEIS A294532;
Clark Kimberling, Nov 03 2017; “Complementary equations”, J. Int. Seq.).

For every printed guide tuple, a(n+1)/a(n) tends to the golden ratio.
The recurrence has forcing u*b(n-1)+v*b(n-2)+w*n+k, computed in ℤ;
b(n) is the positive mex of a(0),…,a(n),b(0),…,b(n-1).
The generic theorem carries explicit sign conditions on u,v,w,k.

The guide, NAME and data use a(0)=1,a(1)=2,b(0)=3, as here;
the source's Mathematica program instead uses a(1)=3,b(0)=2.
The guide's A294565 line has constant -3, whereas that entry's NAME and data
use -2. The printed guide and the separate entry recurrence are both covered,
without identifying these inconsistent source versions.
-/
module

public import Mathlib
public import Enumerative.A294425Recurrence

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Candidates.A294532FamilyCoveringGuide

/-! ## Definitions -/

/-- `mexFrom f m l` scans `m, m+1, …` for at most `f` steps and returns the first value
not in `l` (or `m + f` if the fuel runs out). -/
def mexFrom : ℕ → ℤ → List ℤ → ℤ
  | 0, m, _ => m
  | f + 1, m, l => if m ∈ l then mexFrom f (m + 1) l else m

/-- The least positive integer not in `l` (the Mathematica `mex` of the entries); the fuel
`l.length + 1` suffices by `mex_not_mem`. -/
def mex (l : List ℤ) : ℤ := mexFrom (l.length + 1) 1 l

/-- `hist u v w k n = ([a (n+1), …, a 0], [b (n+1), …, b 0])`: the joint history of the
pair for the forcing `L_n = u b(n-1) + v b(n-2) + w n + k`, newest first.  The start is
`a 0 = 1`, `a 1 = 2`, `b 0 = 3`, `b 1 = mex {a 0, a 1, b 0}`. -/
def hist (u v w k : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([2, 1], [mex [2, 1, 3], 3])
  | n + 1 =>
    let as := (hist u v w k n).1
    let bs := (hist u v w k n).2
    let a2 := as.headD 0 + as.tail.headD 0 + u * bs.headD 0 + v * bs.tail.headD 0 +
      w * ((n : ℤ) + 2) + k
    (a2 :: as, mex (a2 :: as ++ bs) :: bs)

/-- The `a`-sequence: `a 0 = 1`, `a 1 = 2`,
`a n = a(n-1) + a(n-2) + u b(n-1) + v b(n-2) + w n + k`. -/
def a (u v w k : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => (hist u v w k n).1.headD 0

/-- The `b`-sequence: `b 0 = 3` and, for `n ≥ 1`, `b n` is the least positive integer not
among `a 0, …, a n, b 0, …, b (n-1)`. -/
def b (u v w k : ℤ) : ℕ → ℤ
  | 0 => 3
  | n + 1 => (hist u v w k n).2.headD 0

/-- The guide of A294532, in order A294532, …, A294565, as parameter tuples `(u, v, w, k)`
of the forcing `u b(n-1) + v b(n-2) + w n + k`, transcribed from the guide as printed
(including `- 3` on the A294565 line). -/
def guide : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 0, 2), (0, 1, 0, 3), (0, 1, 0, -1),  -- A294532–A294536
   (0, 1, 1, 0), (0, 1, 2, 0), (0, 1, 1, -1), (0, 1, 2, -1),               -- A294537–A294540
   (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 2), (1, 0, 0, 3), (1, 0, 0, -1),  -- A294541–A294545
   (1, 0, 1, 0), (1, 0, 2, 0), (1, 0, 1, -1), (1, 0, 1, 1),                -- A294546–A294549
   (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, -1, 0), (1, 1, 0, 2),  -- A294550–A294554
   (1, 1, 0, 3), (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, 2, 0), (1, 2, 0, 0),  -- A294555–A294559
   (2, 2, 0, 0), (2, 1, 0, 0), (1, -1, 0, 1), (1, -1, 1, 0),               -- A294560–A294563
   (2, -1, 0, -1), (2, -1, 0, -3)]                                         -- A294564–A294565

/-! ## Listed terms for all 34 entries

Each entry is checked against its own definition; for A294565 that is `k = -2`, as distinguished
from the guide's `k = -3` in the header. -/

example : guide.length = 34 := rfl

/-- A294532: all 37 listed terms. -/
example : (List.range 37).map (a 0 1 0 0) =
    [1, 2, 6, 12, 23, 42, 73, 124, 207, 342, 562, 918, 1495, 2429, 3941, 6388, 10348, 16756,
    27125, 43903, 71052, 114980, 186058, 301065, 487151, 788245, 1275426, 2063702, 3339160,
    5402895, 8742089, 14145019, 22887144, 37032200, 59919382, 96951621, 156871043] := by
  decide

/-- A294533: all 37 listed terms. -/
example : (List.range 37).map (a 0 1 0 1) =
    [1, 2, 7, 14, 27, 48, 84, 142, 237, 391, 641, 1046, 1703, 2766, 4487, 7272, 11779, 19072,
    30873, 49968, 80865, 130858, 211749, 342634, 554412, 897076, 1451519, 2348627, 3800179,
    6148840, 9949054, 16097930, 26047021, 42144989, 68192049, 110337078, 178529168] := by
  decide

/-- A294534: all 37 listed terms. -/
example : (List.range 37).map (a 0 1 0 2) =
    [1, 2, 8, 16, 31, 55, 95, 161, 268, 442, 724, 1181, 1921, 3119, 5059, 8198, 13278, 21498,
    34799, 56321, 91145, 147492, 238664, 386184, 624877, 1011091, 1635999, 2647122, 4283155,
    6930312, 11213503, 18143852, 29357393, 47501284, 76858717, 124360042, 201218801] := by
  decide

/-- A294535: all 36 listed terms. -/
example : (List.range 36).map (a 0 1 0 3) =
    [1, 2, 9, 18, 35, 62, 107, 180, 300, 494, 809, 1319, 2145, 3482, 5646, 9148, 14816, 23987,
    38827, 62839, 101692, 164558, 266278, 430865, 697173, 1128069, 1825274, 2953376, 4778684,
    7732095, 12510815, 20242947, 32753801, 52996788, 85750630, 138747460] := by
  decide

/-- A294536: all 37 listed terms. -/
example : (List.range 37).map (a 0 1 0 (-1)) =
    [1, 2, 5, 10, 20, 36, 63, 107, 180, 298, 490, 801, 1305, 2121, 3442, 5580, 9040, 14640,
    23701, 38363, 62087, 100474, 162586, 263086, 425699, 688813, 1114541, 1803384, 2917956,
    4721372, 7639361, 12360767, 20000164, 32360968, 52361170, 84722177, 137083387] := by
  decide

/-- A294537: all 36 listed terms. -/
example : (List.range 36).map (a 0 1 1 0) =
    [1, 2, 8, 17, 34, 62, 109, 187, 314, 521, 857, 1402, 2285, 3715, 6030, 9778, 15843, 25658,
    41540, 67239, 108822, 176106, 284975, 461130, 746156, 1207339, 1953550, 3160946, 5114555,
    8275562, 13390180, 21665808, 35056056, 56721934, 91778062, 148500070] := by
  decide

/-- A294538: all 36 listed terms. -/
example : (List.range 36).map (a 0 1 2 0) =
    [1, 2, 10, 22, 45, 83, 147, 252, 424, 705, 1161, 1901, 3100, 5042, 8186, 13275, 21511,
    34839, 56406, 91304, 147773, 239143, 386985, 626200, 1013260, 1639538, 2652879, 4292501,
    6945467, 11238058, 18183618, 29421772, 47605489, 77027363, 124632957, 201660428] := by
  decide

/-- A294539: all 36 listed terms. -/
example : (List.range 36).map (a 0 1 1 (-1)) =
    [1, 2, 7, 15, 30, 55, 98, 168, 283, 470, 774, 1267, 2066, 3361, 5457, 8850, 14341, 23227,
    37606, 60873, 98521, 159438, 258005, 417491, 675546, 1093089, 1768689, 2861835, 4630583,
    7492479, 12123125, 19615669, 31738861, 51354599, 83093531, 134448203] := by
  decide

/-- A294540: all 36 listed terms. -/
example : (List.range 36).map (a 0 1 2 (-1)) =
    [1, 2, 9, 20, 41, 76, 135, 232, 392, 652, 1075, 1761, 2873, 4674, 7590, 12310, 19949, 32311,
    52316, 84686, 137064, 221815, 358947, 580833, 939854, 1520764, 2460698, 3981545, 6442329,
    10423963, 16866384, 27290442, 44156924, 71447467, 115604495, 187052069] := by
  decide

/-- A294541: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 0 0) =
    [1, 2, 7, 14, 27, 49, 85, 144, 240, 396, 649, 1060, 1725, 2802, 4545, 7366, 11931, 19318,
    31271, 50612, 81907, 132544, 214477, 347049, 561555, 908634, 1470220, 2378886, 3849139,
    6228059, 10077233, 16305328, 26382598, 42687964, 69070601, 111758605] := by
  decide

/-- A294542: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 0 1) =
    [1, 2, 8, 16, 31, 55, 96, 162, 270, 445, 729, 1189, 1934, 3141, 5094, 8255, 13370, 21647,
    35040, 56711, 91776, 148513, 240316, 388857, 629202, 1018089, 1647322, 2665444, 4312800,
    6978279, 11291115, 18269431, 29560584, 47830054, 77390678, 125220773] := by
  decide

/-- A294543: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 0 2) =
    [1, 2, 9, 18, 35, 62, 107, 181, 301, 496, 812, 1324, 2153, 3495, 5667, 9183, 14872, 24078,
    38974, 63077, 102077, 165181, 267286, 432496, 699812, 1132339, 1832183, 2964555, 4796772,
    7761362, 12558170, 20319570, 32877779, 53197389, 86075209, 139272640] := by
  decide

/-- A294544: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 0 3) =
    [1, 2, 10, 20, 39, 69, 119, 200, 333, 548, 897, 1462, 2377, 3858, 6255, 10134, 16411, 26569,
    43005, 69600, 112632, 182260, 294921, 477211, 772163, 1249406, 2021602, 3271042, 5292679,
    8563757, 13856473, 22420268, 36276780, 58697088, 94973909, 153671040] := by
  decide

/-- A294545: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 0 (-1)) =
    [1, 2, 6, 12, 24, 43, 75, 127, 212, 351, 576, 941, 1532, 2489, 4038, 6545, 10602, 17167,
    27790, 44979, 72793, 117797, 190616, 308440, 499084, 807553, 1306667, 2114251, 3420950,
    5535234, 8956218, 14491487, 23447741, 37939265, 61387044, 99326348] := by
  decide

/-- A294546: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 1 0) =
    [1, 2, 9, 19, 38, 69, 121, 207, 347, 575, 945, 1545, 2517, 4091, 6639, 10763, 17438, 28239,
    45717, 73998, 119759, 193803, 313610, 507463, 821125, 1328642, 2149823, 3478523, 5628406,
    9106991, 14735461, 23842518, 38578047, 62420635, 100998755, 163419465] := by
  decide

/-- A294547: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 2 0) =
    [1, 2, 11, 24, 49, 90, 159, 272, 457, 759, 1249, 2044, 3332, 5418, 8795, 14261, 23107,
    37422, 60586, 98068, 158717, 256852, 415639, 672564, 1088279, 1760922, 2849283, 4610290,
    7459661, 12070042, 19529797, 31599936, 51129833, 82729872, 133859811, 216589792] := by
  decide

/-- A294548: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 1 (-1)) =
    [1, 2, 8, 17, 34, 62, 110, 188, 316, 524, 862, 1410, 2298, 3736, 6065, 9834, 15934, 25805,
    41778, 67624, 109445, 177114, 286606, 463769, 750426, 1214248, 1964729, 3179034, 5143822,
    8322917, 13466803, 21789786, 35256657, 57046513, 92303242, 149349829] := by
  decide

/-- A294549: all 36 listed terms. -/
example : (List.range 36).map (a 1 0 1 1) =
    [1, 2, 10, 21, 42, 76, 133, 226, 379, 627, 1030, 1683, 2741, 4454, 7227, 11715, 18978,
    30731, 49750, 80524, 130319, 210890, 341258, 552199, 893510, 1445764, 2339331, 3785154,
    6124546, 9909763, 16034374, 25944204, 41978647, 67922922, 109901642, 177824639] := by
  decide

/-- A294550: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 0 0) =
    [1, 2, 10, 21, 42, 76, 133, 226, 379, 628, 1032, 1687, 2748, 4466, 7247, 11748, 19032,
    30819, 49893, 80757, 130697, 211503, 342251, 553807, 896113, 1449977, 2346149, 3796187,
    6142399, 9938651, 16081117, 26019837, 42101025, 68120935, 110222035, 178343047] := by
  decide

/-- A294551: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 0 1) =
    [1, 2, 11, 23, 46, 83, 145, 246, 411, 680, 1117, 1825, 2972, 4829, 7835, 12700, 20573,
    33313, 53928, 87285, 141260, 228595, 369907, 598556, 968519, 1567133, 2535712, 4102907,
    6638683, 10741656, 17380407, 28122133, 45502612, 73624819, 119127507, 192752404] := by
  decide

/-- A294552: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 1 0) =
    [1, 2, 12, 26, 53, 97, 171, 292, 490, 812, 1336, 2186, 3563, 5793, 9403, 15246, 24702,
    40004, 64765, 104831, 169661, 274560, 444292, 718927, 1163298, 1882307, 3045690, 4928085,
    7973866, 12902045, 20876008, 33778153, 54654264, 88432523, 143086896, 231519531] := by
  decide

/-- A294553: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 (-1) 0) =
    [1, 2, 8, 16, 31, 55, 96, 163, 272, 449, 736, 1201, 1954, 3174, 5149, 8345, 13517, 21886,
    35428, 57340, 92795, 150163, 242987, 393180, 636198, 1029410, 1665641, 2695086, 4360764,
    7055888, 11416691, 18472619, 29889351, 48362012, 78251406, 126613462] := by
  decide

/-- A294554: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 0 2) =
    [1, 2, 12, 25, 50, 90, 157, 266, 444, 733, 1203, 1965, 3199, 5197, 8431, 13665, 22135,
    35841, 58019, 93905, 151971, 245925, 397948, 643928, 1041933, 1685920, 2727914, 4413897,
    7141876, 11555840, 18697785, 30253696, 48951554, 79205325, 128156956, 207362360] := by
  decide

/-- A294555: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 0 3) =
    [1, 2, 13, 27, 54, 97, 169, 286, 477, 787, 1290, 2106, 3428, 5568, 9032, 14638, 23710,
    38390, 62144, 100580, 162772, 263402, 426226, 689682, 1115965, 1805707, 2921734, 4727505,
    7649305, 12376878, 20026253, 32403203, 52429530, 84832809, 137262417, 222095306] := by
  decide

/-- A294556: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 1 1) =
    [1, 2, 13, 28, 57, 104, 183, 312, 523, 866, 1423, 2327, 3792, 6164, 10004, 16219, 26277,
    42553, 68890, 111506, 180462, 292037, 472571, 764683, 1237332, 2002097, 3239515, 5241701,
    8481308, 13723104, 22204510, 35927715, 58132329, 94060151, 152192590, 246252854] := by
  decide

/-- A294557: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 1 (-1)) =
    [1, 2, 11, 24, 49, 90, 159, 272, 457, 759, 1250, 2046, 3336, 5425, 8807, 14281, 23140,
    37476, 60674, 98211, 158949, 257228, 416249, 673552, 1089879, 1763512, 2853475, 4617074,
    7470639, 12087806, 19558541, 31646446, 51205089, 82851640, 134056837, 216908588] := by
  decide

/-- A294558: all 36 listed terms. -/
example : (List.range 36).map (a 1 1 2 0) =
    [1, 2, 14, 31, 64, 118, 209, 358, 602, 999, 1644, 2690, 4386, 7133, 11580, 18778, 30427,
    49278, 79782, 129141, 209008, 338238, 547339, 885674, 1433114, 2318893, 3752116, 6071122,
    9823356, 15894601, 25718084, 41612816, 67331035, 108943990, 176275168, 285219305] := by
  decide

/-- A294559: all 36 listed terms. -/
example : (List.range 36).map (a 1 2 0 0) =
    [1, 2, 13, 28, 57, 104, 183, 312, 523, 866, 1423, 2327, 3793, 6166, 10008, 16226, 26289,
    42573, 68923, 111560, 180550, 292180, 472803, 765059, 1237941, 2003083, 3241112, 5244286,
    8485492, 13729875, 22215467, 35945445, 58161018, 94106572, 152267702, 246374389] := by
  decide

/-- A294560: all 35 listed terms. -/
example : (List.range 35).map (a 2 2 0 0) =
    [1, 2, 17, 37, 76, 139, 245, 418, 701, 1161, 1908, 3119, 5081, 8258, 13401, 21727, 35202,
    57007, 92291, 149384, 241765, 391243, 633106, 1024451, 1657663, 2682224, 4340001, 7022343,
    11362466, 18384935, 29747531, 48132600, 77880269, 126013011, 203893428] := by
  decide

/-- A294561: all 36 listed terms. -/
example : (List.range 36).map (a 2 1 0 0) =
    [1, 2, 14, 30, 61, 111, 195, 332, 556, 920, 1511, 2469, 4023, 6539, 10612, 17204, 27872,
    45135, 73069, 118269, 191406, 309746, 501226, 811049, 1312355, 2123487, 3435928, 5559506,
    8995529, 14555133, 23550763, 38106000, 61656870, 99762980, 161419963, 261183059] := by
  decide

/-- A294562: all 36 listed terms. -/
example : (List.range 36).map (a 1 (-1) 0 1) =
    [1, 2, 5, 10, 17, 29, 48, 80, 130, 212, 344, 558, 904, 1465, 2371, 3838, 6211, 10051, 16264,
    26317, 42583, 68902, 111487, 180391, 291881, 472274, 764157, 1236433, 2000592, 3237027,
    5237621, 8474650, 13712273, 22186925, 35899200, 58086127] := by
  decide

/-- A294563: all 36 listed terms. -/
example : (List.range 36).map (a 1 (-1) 1 0) =
    [1, 2, 6, 12, 24, 42, 73, 123, 205, 339, 555, 906, 1474, 2394, 3883, 6293, 10193, 16504,
    26716, 43240, 69978, 113240, 183241, 296505, 479771, 776302, 1256100, 2032430, 3288559,
    5321019, 8609609, 13930660, 22540302, 36470996, 59011333, 95482365] := by
  decide

/-- A294564: all 37 listed terms. -/
example : (List.range 37).map (a 2 (-1) 0 (-1)) =
    [1, 2, 7, 14, 27, 50, 86, 146, 243, 401, 657, 1074, 1747, 2838, 4603, 7460, 12083, 19564,
    31669, 51256, 82949, 134230, 217205, 351464, 568698, 920192, 1488921, 2409145, 3898099,
    6307278, 10205412, 16512726, 26718175, 43230939, 69949153, 113180132, 183129326] := by
  decide

/-- A294565: all 37 listed terms. -/
example : (List.range 37).map (a 2 (-1) 0 (-2)) =
    [1, 2, 6, 12, 25, 44, 77, 130, 217, 360, 590, 964, 1569, 2549, 4135, 6702, 10856, 17578,
    28455, 46055, 74533, 120614, 195173, 315814, 511015, 826858, 1337903, 2164792, 3502727,
    5667552, 9170313, 14837900, 24008249, 38846186, 62854473, 101700698, 164555211] := by
  decide

example : (List.range 12).map (b 0 1 0 0) = [3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16] := by
  decide

/-! ## `mex` API -/

/-- Specification of the bounded upward scan `mexFrom`. -/
theorem mexFrom_spec (l : List ℤ) : ∀ (f : ℕ) (m : ℤ),
    m ≤ mexFrom f m l ∧ mexFrom f m l ≤ m + f ∧
    (∀ k, m ≤ k → k < mexFrom f m l → k ∈ l) ∧
    (mexFrom f m l ∉ l ∨ mexFrom f m l = m + f) := by
  intro f
  induction f with
  | zero =>
    intro m
    refine ⟨le_rfl, by simp [mexFrom], fun k h1 h2 => ?_, Or.inr (by simp [mexFrom])⟩
    rw [mexFrom] at h2
    omega
  | succ f ih =>
    intro m
    by_cases hm : m ∈ l
    · obtain ⟨h1, h2, h3, h4⟩ := ih (m + 1)
      rw [mexFrom, ite_eq_left hm]
      refine ⟨by omega, by push_cast; omega, fun k hk hk' => ?_,
        h4.imp id fun h => by push_cast; omega⟩
      rcases eq_or_lt_of_le hk with rfl | hk
      · exact hm
      · exact h3 k (by omega) hk'
    · rw [mexFrom, ite_eq_right hm]
      exact ⟨le_rfl, by omega, fun k hk hk' => by omega, Or.inl hm⟩

/-- `mex l` is positive. -/
theorem one_le_mex (l : List ℤ) : 1 ≤ mex l := (mexFrom_spec l _ 1).1

/-- Pigeonhole: `mex l ≤ l.length + 1`. -/
theorem mex_le (l : List ℤ) : mex l ≤ l.length + 1 := by
  by_contra h
  obtain ⟨-, -, h3, -⟩ := mexFrom_spec l (l.length + 1) 1
  have hsub : Finset.Ico (1 : ℤ) (l.length + 2) ⊆ l.toFinset := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [List.mem_toFinset]
    exact h3 k hk.1 (by unfold mex at h; omega)
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Ico] at hcard
  have hlen := List.toFinset_card_le l
  omega

/-- Every positive integer below `mex l` lies in `l`. -/
theorem mem_of_lt_mex {l : List ℤ} {k : ℤ} (hk1 : 1 ≤ k) (hk : k < mex l) : k ∈ l :=
  (mexFrom_spec l _ 1).2.2.1 k hk1 hk

/-- `mex l` is not in `l`. -/
theorem mex_not_mem (l : List ℤ) : mex l ∉ l := by
  rcases (mexFrom_spec l (l.length + 1) 1).2.2.2 with h | h
  · exact h
  · have hle := mex_le l
    unfold mex at hle
    push_cast at h
    omega

/-- If `l ⊆ l'` and `mex l ∈ l'`, then `mex l < mex l'`. -/
theorem mex_lt_mex {l l' : List ℤ} (hsub : ∀ x ∈ l, x ∈ l') (hmem : mex l ∈ l') :
    mex l < mex l' := by
  by_contra h
  have hne : mex l' ≠ mex l := fun heq => mex_not_mem l' (heq ▸ hmem)
  have hlt : mex l' < mex l := lt_of_le_of_ne (not_lt.mp h) hne
  exact mex_not_mem l' (hsub _ (mem_of_lt_mex (one_le_mex l') hlt))

/-! ## The recurrences -/

section Recurrence

variable (u v w k : ℤ)

/-- One step of the history extends the `a`-list by `a (n+2)`. -/
theorem hist_fst_succ (n : ℕ) :
    (hist u v w k (n + 1)).1 = a u v w k (n + 2) :: (hist u v w k n).1 := rfl

/-- One step of the history extends the `b`-list by `b (n+2)`. -/
theorem hist_snd_succ (n : ℕ) :
    (hist u v w k (n + 1)).2 = b u v w k (n + 2) :: (hist u v w k n).2 := rfl

/-- The second entry of the `a`-history `hist n` is `a n`. -/
theorem hist_fst_tail_headD (n : ℕ) : (hist u v w k n).1.tail.headD 0 = a u v w k n := by
  cases n with
  | zero => rfl
  | succ n => rw [hist_fst_succ]; rfl

/-- The second entry of the `b`-history `hist n` is `b n`. -/
theorem hist_snd_tail_headD (n : ℕ) : (hist u v w k n).2.tail.headD 0 = b u v w k n := by
  cases n with
  | zero => rfl
  | succ n => rw [hist_snd_succ]; rfl

/-- The defining recurrence `a (n+2) = a (n+1) + a n + u b (n+1) + v b n + w (n+2) + k`. -/
theorem a_add_two (n : ℕ) :
    a u v w k (n + 2) = a u v w k (n + 1) + a u v w k n + u * b u v w k (n + 1) +
      v * b u v w k n + w * ((n : ℤ) + 2) + k := by
  rw [← hist_fst_tail_headD u v w k n, ← hist_snd_tail_headD u v w k n]
  rfl

/-- `b 0 = 3`. -/
theorem b_zero : b u v w k 0 = 3 := rfl

/-- `b 1 = mex [a 1, a 0, b 0]`. -/
theorem b_one : b u v w k 1 = mex [2, 1, 3] := rfl

/-- `b (n+2)` is the `mex` of `a 0, …, a (n+2), b 0, …, b (n+1)`. -/
theorem b_add_two (n : ℕ) :
    b u v w k (n + 2) = mex (a u v w k (n + 2) :: (hist u v w k n).1 ++ (hist u v w k n).2) :=
  rfl

/-- Both histories in `hist n` have length `n + 2`. -/
theorem hist_length (n : ℕ) :
    (hist u v w k n).1.length = n + 2 ∧ (hist u v w k n).2.length = n + 2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [hist_fst_succ, hist_snd_succ, List.length_cons, List.length_cons, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Linear bound: `b n ≤ 2n + 3`. -/
theorem b_le (n : ℕ) : b u v w k n ≤ 2 * n + 3 := by
  match n with
  | 0 => rw [b_zero]; decide
  | 1 => rw [b_one]; decide
  | n + 2 =>
    rw [b_add_two]
    refine (mex_le _).trans ?_
    simp only [List.length_cons, List.length_append, (hist_length u v w k n).1,
      (hist_length u v w k n).2]
    push_cast
    omega

/-- `b` is strictly increasing. -/
theorem b_lt_succ (n : ℕ) : b u v w k n < b u v w k (n + 1) := by
  match n with
  | 0 => rw [b_zero, b_one]; decide
  | 1 =>
    rw [b_add_two u v w k 0, b_one]
    apply mex_lt_mex
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [hist, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      omega
    · simp [hist]
  | n + 2 =>
    rw [b_add_two u v w k (n + 1), b_add_two u v w k n, hist_fst_succ, hist_snd_succ]
    apply mex_lt_mex
    · intro x hx
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      tauto
    · rw [← b_add_two]
      simp

/-- Lower bound: `n + 3 ≤ b n`. -/
theorem le_b (n : ℕ) : (n : ℤ) + 3 ≤ b u v w k n := by
  induction n with
  | zero => rw [b_zero]; decide
  | succ n ih =>
    have h := b_lt_succ u v w k n
    push_cast
    omega

end Recurrence

/-! ## Growth and the forcing bound

Throughout, the parameters satisfy the sign conditions
`0 ≤ u`, `0 ≤ u + v`, `0 ≤ u + v + w`, `0 ≤ 2u + v + k`, which hold for every member of
the guide.  Under them the forcing `L_n` is nonnegative because `b(n-1) - b(n-2) ≥ 1` and
`b(n-2) ≥ n + 1`. -/

section Growth

variable {u v w k : ℤ}

/-- The forcing `u b (n+1) + v b n + w (n+2) + k` is nonnegative under the sign
conditions. -/
theorem forcing_nonneg (hu : 0 ≤ u) (huv : 0 ≤ u + v) (huvw : 0 ≤ u + v + w)
    (hk : 0 ≤ 2 * u + v + k) (n : ℕ) :
    0 ≤ u * b u v w k (n + 1) + v * b u v w k n + w * ((n : ℤ) + 2) + k := by
  have hgap : 0 ≤ b u v w k (n + 1) - b u v w k n - 1 := by
    have h := b_lt_succ u v w k n
    omega
  have hlow : 0 ≤ b u v w k n - ((n : ℤ) + 3) := by
    have h := le_b u v w k n
    omega
  have h1 : 0 ≤ u * (b u v w k (n + 1) - b u v w k n - 1) := mul_nonneg hu hgap
  have h2 : 0 ≤ (u + v) * (b u v w k n - ((n : ℤ) + 3)) := mul_nonneg huv hlow
  have h3 : 0 ≤ (u + v + w) * ((n : ℤ) + 2) := mul_nonneg huvw (by positivity)
  have hid : u * b u v w k (n + 1) + v * b u v w k n + w * ((n : ℤ) + 2) + k =
      u * (b u v w k (n + 1) - b u v w k n - 1) + (u + v) * (b u v w k n - ((n : ℤ) + 3)) +
        (u + v + w) * ((n : ℤ) + 2) + (2 * u + v + k) := by ring
  rw [hid]
  linarith

/-- The forcing is at most `(5|u| + 3|v| + 2|w| + |k|) (n+1)`. -/
theorem forcing_le (n : ℕ) :
    u * b u v w k (n + 1) + v * b u v w k n + w * ((n : ℤ) + 2) + k ≤
      (5 * |u| + 3 * |v| + 2 * |w| + |k|) * ((n : ℤ) + 1) := by
  have hb1 := b_le u v w k (n + 1)
  have hb0 := b_le u v w k n
  have hb1' := le_b u v w k (n + 1)
  have hb0' := le_b u v w k n
  push_cast at hb1 hb1'
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have e1 : u * b u v w k (n + 1) ≤ |u| * (2 * (n : ℤ) + 5) :=
    calc u * b u v w k (n + 1) ≤ |u| * b u v w k (n + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self u) (by omega)
      _ ≤ |u| * (2 * (n : ℤ) + 5) := mul_le_mul_of_nonneg_left (by omega) (abs_nonneg u)
  have e2 : v * b u v w k n ≤ |v| * (2 * (n : ℤ) + 3) :=
    calc v * b u v w k n ≤ |v| * b u v w k n :=
          mul_le_mul_of_nonneg_right (le_abs_self v) (by omega)
      _ ≤ |v| * (2 * (n : ℤ) + 3) := mul_le_mul_of_nonneg_left (by omega) (abs_nonneg v)
  have e3 : w * ((n : ℤ) + 2) ≤ |w| * ((n : ℤ) + 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self w) (by omega)
  have e4 : k ≤ |k| := le_abs_self k
  have f1 : 0 ≤ |u| * (n : ℤ) := mul_nonneg (abs_nonneg u) hn
  have f2 : 0 ≤ |v| * (n : ℤ) := mul_nonneg (abs_nonneg v) hn
  have f3 : 0 ≤ |w| * (n : ℤ) := mul_nonneg (abs_nonneg w) hn
  have f4 : 0 ≤ |k| * (n : ℤ) := mul_nonneg (abs_nonneg k) hn
  linarith

/-- The forcing term `a (n+2) - a (n+1) - a n` is linearly bounded (over `ℝ`). -/
theorem abs_forcing_le (hu : 0 ≤ u) (huv : 0 ≤ u + v) (huvw : 0 ≤ u + v + w)
    (hk : 0 ≤ 2 * u + v + k) (n : ℕ) :
    |(a u v w k (n + 2) : ℝ) - a u v w k (n + 1) - a u v w k n| ≤
      ((5 * |u| + 3 * |v| + 2 * |w| + |k| : ℤ) : ℝ) * ((n : ℝ) + 1) := by
  have hrec := a_add_two u v w k n
  have h0 := forcing_nonneg hu huv huvw hk n
  have h1 := forcing_le (u := u) (v := v) (w := w) (k := k) n
  have hint : |a u v w k (n + 2) - a u v w k (n + 1) - a u v w k n| ≤
      (5 * |u| + 3 * |v| + 2 * |w| + |k|) * ((n : ℤ) + 1) := by
    rw [abs_le]
    constructor <;> linarith
  have hreal : ((|a u v w k (n + 2) - a u v w k (n + 1) - a u v w k n| : ℤ) : ℝ) ≤
      (((5 * |u| + 3 * |v| + 2 * |w| + |k|) * ((n : ℤ) + 1) : ℤ) : ℝ) := by
    exact_mod_cast hint
  push_cast at hreal ⊢
  exact hreal

/-- Geometric growth: `φ ^ n ≤ a n`, since `a 0 = 1`, `a 1 = 2` and the forcing is
nonnegative. -/
theorem goldenRatio_pow_le_a (hu : 0 ≤ u) (huv : 0 ≤ u + v) (huvw : 0 ≤ u + v + w)
    (hk : 0 ≤ 2 * u + v + k) (n : ℕ) : Real.goldenRatio ^ n ≤ a u v w k n := by
  have key : ∀ n, Real.goldenRatio ^ n ≤ a u v w k n ∧
      Real.goldenRatio ^ (n + 1) ≤ a u v w k (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h2 := Real.goldenRatio_lt_two
      have ha0 : ((a u v w k 0 : ℤ) : ℝ) = 1 := by norm_num [a]
      have ha1 : ((a u v w k 1 : ℤ) : ℝ) = 2 := by norm_num [a, hist]
      rw [ha0, ha1, zero_add, pow_one, pow_zero]
      exact ⟨le_rfl, h2.le⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hint : a u v w k (n + 1) + a u v w k n ≤ a u v w k (n + 2) := by
        have hrec := a_add_two u v w k n
        have h0 := forcing_nonneg hu huv huvw hk n
        linarith
      have hreal : (a u v w k (n + 1) : ℝ) + a u v w k n ≤ a u v w k (n + 2) := by
        exact_mod_cast hint
      have hpow : Real.goldenRatio ^ (n + 2) =
          Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by
        rw [← Real.goldenRatio_pow_sub_goldenRatio_pow n]
        ring
      rw [show n + 1 + 1 = n + 2 by rfl, hpow]
      linarith [ih.1, ih.2]
  exact (key n).1

/-- **General theorem.** For any integer parameters with `0 ≤ u`, `0 ≤ u + v`,
`0 ≤ u + v + w` and `0 ≤ 2u + v + k`, the solution `a` of
`a(n) = a(n-1) + a(n-2) + u b(n-1) + v b(n-2) + w n + k` (with `a 0 = 1`, `a 1 = 2`,
`b 0 = 3`, `b` the `mex` sequence) satisfies `a (n+1) / a n → (1 + √5)/2`. -/
theorem tendsto_ratio_goldenRatio_of_nonneg (hu : 0 ≤ u) (huv : 0 ≤ u + v)
    (huvw : 0 ≤ u + v + w) (hk : 0 ≤ 2 * u + v + k) :
    Tendsto (fun n => (a u v w k (n + 1) : ℝ) / a u v w k n) atTop (𝓝 ((1 + √5) / 2)) :=
  Candidates.A294425Recurrence.tendsto_ratio_goldenRatio_of_linear_forcing
    (fun n => (a u v w k n : ℝ)) _ Real.goldenRatio Real.one_lt_goldenRatio
    (abs_forcing_le hu huv huvw hk) (goldenRatio_pow_le_a hu huv huvw hk)

end Growth

/-! ## The conjecture -/

/-- Every member of the guide satisfies the sign conditions of
`tendsto_ratio_goldenRatio_of_nonneg`. -/
theorem guide_sign_conditions : ∀ p ∈ guide,
    0 ≤ p.1 ∧ 0 ≤ p.1 + p.2.1 ∧ 0 ≤ p.1 + p.2.1 + p.2.2.1 ∧
      0 ≤ 2 * p.1 + p.2.1 + p.2.2.2 := by
  decide

/-- For all 34 printed guide forcings, `a(n+1)/a(n)` tends to the golden
ratio (Clark Kimberling, Nov 03 2017). The index shift gives the same limit
as the source's `a(n)/a(n-1)`. Every denominator is positive by
`goldenRatio_pow_le_a`. -/
theorem a294532_guide_conjecture : ∀ p ∈ guide,
    Tendsto (fun n => (a p.1 p.2.1 p.2.2.1 p.2.2.2 (n + 1) : ℝ) / a p.1 p.2.1 p.2.2.1 p.2.2.2 n)
      atTop (𝓝 ((1 + √5) / 2)) := by
  intro p hp
  obtain ⟨hu, huv, huvw, hk⟩ := guide_sign_conditions p hp
  exact tendsto_ratio_goldenRatio_of_nonneg hu huv huvw hk

/-- **The A294565 entry's own recurrence.** The A294565 entry (name and data) uses
`a(n) = a(n-1) + a(n-2) + 2 b(n-1) - b(n-2) - 2`, whereas the guide line prints `- 3`;
this instance has golden-ratio growth as well. -/
theorem a294565_entry_ratio_tendsto_goldenRatio :
    Tendsto (fun n => (a 2 (-1) 0 (-2) (n + 1) : ℝ) / a 2 (-1) 0 (-2) n) atTop
      (𝓝 ((1 + √5) / 2)) :=
  tendsto_ratio_goldenRatio_of_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Candidates.A294532FamilyCoveringGuide

