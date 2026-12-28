import MRCN.Affine

/- Generated proof of the straight-line half of Lemma 5.5. The generator
   chooses witnesses and a chain of inequalities, but proves every comparison.
   Rows in the paper are 1..8; witness indices are 0..9. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace MRCN.Obstruction

-- -...-.-+
-- --+.+...
-- -+-.-+++
-- -..-+-+-
-- +-....+-
-- +.-+..+.
-- ..+.-.+.
-- ..+..-.+
-- +.+-.+--
-- ++.+-.-.

structure Table (F : Fin 8 → Form) (W : Fin 10 → Pt) : Prop where
  s01 : (F 0).val (W 0) < 0
  s05 : (F 4).val (W 0) < 0
  s07 : (F 6).val (W 0) < 0
  s08 : 0 < (F 7).val (W 0)
  s11 : (F 0).val (W 1) < 0
  s12 : (F 1).val (W 1) < 0
  s13 : 0 < (F 2).val (W 1)
  s15 : 0 < (F 4).val (W 1)
  s21 : (F 0).val (W 2) < 0
  s22 : 0 < (F 1).val (W 2)
  s23 : (F 2).val (W 2) < 0
  s25 : (F 4).val (W 2) < 0
  s26 : 0 < (F 5).val (W 2)
  s27 : 0 < (F 6).val (W 2)
  s28 : 0 < (F 7).val (W 2)
  s31 : (F 0).val (W 3) < 0
  s34 : (F 3).val (W 3) < 0
  s35 : 0 < (F 4).val (W 3)
  s36 : (F 5).val (W 3) < 0
  s37 : 0 < (F 6).val (W 3)
  s38 : (F 7).val (W 3) < 0
  s41 : 0 < (F 0).val (W 4)
  s42 : (F 1).val (W 4) < 0
  s47 : 0 < (F 6).val (W 4)
  s48 : (F 7).val (W 4) < 0
  s51 : 0 < (F 0).val (W 5)
  s53 : (F 2).val (W 5) < 0
  s54 : 0 < (F 3).val (W 5)
  s57 : 0 < (F 6).val (W 5)
  s63 : 0 < (F 2).val (W 6)
  s65 : (F 4).val (W 6) < 0
  s67 : 0 < (F 6).val (W 6)
  s73 : 0 < (F 2).val (W 7)
  s76 : (F 5).val (W 7) < 0
  s78 : 0 < (F 7).val (W 7)
  s81 : 0 < (F 0).val (W 8)
  s83 : 0 < (F 2).val (W 8)
  s84 : (F 3).val (W 8) < 0
  s86 : 0 < (F 5).val (W 8)
  s87 : (F 6).val (W 8) < 0
  s88 : (F 7).val (W 8) < 0
  s91 : 0 < (F 0).val (W 9)
  s92 : 0 < (F 1).val (W 9)
  s94 : 0 < (F 3).val (W 9)
  s95 : (F 4).val (W 9) < 0
  s97 : (F 6).val (W 9) < 0

structure Signs (m b x y : Vec) : Prop where
  s01 : y 0 < m 1 * x 0 + b 1
  s05 : y 0 < m 5 * x 0 + b 5
  s07 : y 0 < m 7 * x 0 + b 7
  s08 : m 8 * x 0 + b 8 < y 0
  s11 : y 1 < m 1 * x 1 + b 1
  s12 : y 1 < m 2 * x 1 + b 2
  s13 : m 3 * x 1 + b 3 < y 1
  s15 : m 5 * x 1 + b 5 < y 1
  s21 : y 2 < m 1 * x 2 + b 1
  s22 : m 2 * x 2 + b 2 < y 2
  s23 : y 2 < m 3 * x 2 + b 3
  s25 : y 2 < m 5 * x 2 + b 5
  s26 : m 6 * x 2 + b 6 < y 2
  s27 : m 7 * x 2 + b 7 < y 2
  s28 : m 8 * x 2 + b 8 < y 2
  s31 : y 3 < m 1 * x 3 + b 1
  s34 : y 3 < m 4 * x 3 + b 4
  s35 : m 5 * x 3 + b 5 < y 3
  s36 : y 3 < m 6 * x 3 + b 6
  s37 : m 7 * x 3 + b 7 < y 3
  s38 : y 3 < m 8 * x 3 + b 8
  s41 : m 1 * x 4 + b 1 < y 4
  s42 : y 4 < m 2 * x 4 + b 2
  s47 : m 7 * x 4 + b 7 < y 4
  s48 : y 4 < m 8 * x 4 + b 8
  s51 : m 1 * x 5 + b 1 < y 5
  s53 : y 5 < m 3 * x 5 + b 3
  s54 : m 4 * x 5 + b 4 < y 5
  s57 : m 7 * x 5 + b 7 < y 5
  s63 : m 3 * x 6 + b 3 < y 6
  s65 : y 6 < m 5 * x 6 + b 5
  s67 : m 7 * x 6 + b 7 < y 6
  s73 : m 3 * x 7 + b 3 < y 7
  s76 : y 7 < m 6 * x 7 + b 6
  s78 : m 8 * x 7 + b 8 < y 7
  s81 : m 1 * x 8 + b 1 < y 8
  s83 : m 3 * x 8 + b 3 < y 8
  s84 : y 8 < m 4 * x 8 + b 4
  s86 : m 6 * x 8 + b 6 < y 8
  s87 : y 8 < m 7 * x 8 + b 7
  s88 : y 8 < m 8 * x 8 + b 8
  s91 : m 1 * x 9 + b 1 < y 9
  s92 : m 2 * x 9 + b 2 < y 9
  s94 : m 4 * x 9 + b 4 < y 9
  s95 : y 9 < m 5 * x 9 + b 5
  s97 : y 9 < m 7 * x 9 + b 7

private theorem reflected {m b x y : Vec} (h : Signs m b x y) :
    Signs (fun i => -m i) b (fun a => -x a) y := by
  constructor <;> simp only [neg_mul_neg] <;> first
    | exact h.s01
    | exact h.s05
    | exact h.s07
    | exact h.s08
    | exact h.s11
    | exact h.s12
    | exact h.s13
    | exact h.s15
    | exact h.s21
    | exact h.s22
    | exact h.s23
    | exact h.s25
    | exact h.s26
    | exact h.s27
    | exact h.s28
    | exact h.s31
    | exact h.s34
    | exact h.s35
    | exact h.s36
    | exact h.s37
    | exact h.s38
    | exact h.s41
    | exact h.s42
    | exact h.s47
    | exact h.s48
    | exact h.s51
    | exact h.s53
    | exact h.s54
    | exact h.s57
    | exact h.s63
    | exact h.s65
    | exact h.s67
    | exact h.s73
    | exact h.s76
    | exact h.s78
    | exact h.s81
    | exact h.s83
    | exact h.s84
    | exact h.s86
    | exact h.s87
    | exact h.s88
    | exact h.s91
    | exact h.s92
    | exact h.s94
    | exact h.s95
    | exact h.s97

private theorem contradictionOrdered (m b x y : Vec) (h : Signs m b x y)
    (s18 : m 1 < m 8) : False := by
  have s38 : m 3 < m 8 := compareSlope (rise s18.le (lt_trans h.s81 h.s88) (lt_trans h.s28 h.s21)).2 (lt_trans h.s83 h.s88) (lt_trans h.s28 h.s23)
  have s78 : m 7 < m 8 := compareSlope (rise s18.le (lt_trans h.s41 h.s48) (lt_trans h.s08 h.s01)).2 (lt_trans h.s47 h.s48) (lt_trans h.s08 h.s07)
  have s58 : m 5 < m 8 := compareSlope (rise s78.le (lt_trans h.s37 h.s38) (lt_trans h.s08 h.s07)).2 (lt_trans h.s35 h.s38) (lt_trans h.s08 h.s05)
  have s12 : m 1 < m 2 := compareSlope (rise s18.le (lt_trans h.s41 h.s48) (lt_trans h.s28 h.s21)).2 (lt_trans h.s41 h.s42) (lt_trans h.s22 h.s21)
  have s17 : m 1 < m 7 := compareSlope (rise s18.le (lt_trans h.s81 h.s88) (lt_trans h.s28 h.s21)).2 (lt_trans h.s81 h.s87) (lt_trans h.s27 h.s21)
  have s37 : m 3 < m 7 := compareSlope (rise s38.le (lt_trans h.s83 h.s88) (lt_trans h.s28 h.s23)).2 (lt_trans h.s83 h.s87) (lt_trans h.s27 h.s23)
  have s56 : m 5 < m 6 := compareSlope (rise s58.le (lt_trans h.s35 h.s38) (lt_trans h.s28 h.s25)).2 (lt_trans h.s35 h.s36) (lt_trans h.s26 h.s25)
  have s47 : m 4 < m 7 := compareSlope (rise s17.le (lt_trans h.s91 h.s97) (lt_trans h.s37 h.s31)).2 (lt_trans h.s94 h.s97) (lt_trans h.s37 h.s34)
  have s67 : m 6 < m 7 := compareSlope (rise s17.le (lt_trans h.s81 h.s87) (lt_trans h.s37 h.s31)).2 (lt_trans h.s86 h.s87) (lt_trans h.s37 h.s36)
  have s48 : m 4 < m 8 := lt_trans s47 s78
  have s57 : m 5 < m 7 := lt_trans s56 s67
  have s68 : m 6 < m 8 := lt_trans s67 s78
  have s15 : m 1 < m 5 := compareSlope (rise s17.le (lt_trans h.s91 h.s97) (lt_trans h.s37 h.s31)).2 (lt_trans h.s91 h.s95) (lt_trans h.s35 h.s31)
  have s34 : m 3 < m 4 := compareSlope (rise s37.le (lt_trans h.s83 h.s87) (lt_trans h.s57 h.s53)).2 (lt_trans h.s83 h.s84) (lt_trans h.s54 h.s53)
  have s45 : m 4 < m 5 := compareSlope (rise s47.le (lt_trans h.s94 h.s97) (lt_trans h.s37 h.s34)).2 (lt_trans h.s94 h.s95) (lt_trans h.s35 h.s34)
  have s25 : m 2 < m 5 := compareSlope (rise s15.le (lt_trans h.s91 h.s95) (lt_trans h.s15 h.s11)).2 (lt_trans h.s92 h.s95) (lt_trans h.s15 h.s12)
  have s16 : m 1 < m 6 := lt_trans s15 s56
  have s26 : m 2 < m 6 := lt_trans s25 s56
  have s27 : m 2 < m 7 := lt_trans s25 s57
  have s28 : m 2 < m 8 := lt_trans s25 s58
  have s35 : m 3 < m 5 := lt_trans s34 s45
  have s36 : m 3 < m 6 := lt_trans s35 s56
  have s46 : m 4 < m 6 := lt_trans s45 s56
  have s23 : m 2 < m 3 := compareSlope (rise s25.le (lt_trans h.s22 h.s25) (lt_trans h.s15 h.s12)).2 (lt_trans h.s22 h.s23) (lt_trans h.s13 h.s12)
  have s13 : m 1 < m 3 := lt_trans s12 s23
  have s14 : m 1 < m 4 := lt_trans s13 s34
  have s24 : m 2 < m 4 := lt_trans s23 s34
  have x2312 : Xij m b 2 3 < Xij m b 1 2 := lt_trans (crossed (b := b) s23 (lt_trans h.s22 h.s23)) (before (b := b) s12 (lt_trans h.s22 h.s21))
  have x2512 : Xij m b 2 5 < Xij m b 1 2 := lt_trans (crossed (b := b) s25 (lt_trans h.s22 h.s25)) (before (b := b) s12 (lt_trans h.s22 h.s21))
  have x1227 : Xij m b 1 2 < Xij m b 2 7 := lt_trans (crossed (b := b) s12 (lt_trans h.s41 h.s42)) (before (b := b) s27 (lt_trans h.s47 h.s42))
  have x1334 : Xij m b 1 3 < Xij m b 3 4 := lt_trans (crossed (b := b) s13 (lt_trans h.s51 h.s53)) (before (b := b) s34 (lt_trans h.s54 h.s53))
  have x1446 : Xij m b 1 4 < Xij m b 4 6 := lt_trans (crossed (b := b) s14 (lt_trans h.s81 h.s84)) (before (b := b) s46 (lt_trans h.s86 h.s84))
  have x5615 : Xij m b 5 6 < Xij m b 1 5 := lt_trans (crossed (b := b) s56 (lt_trans h.s35 h.s36)) (before (b := b) s15 (lt_trans h.s35 h.s31))
  have x5815 : Xij m b 5 8 < Xij m b 1 5 := lt_trans (crossed (b := b) s58 (lt_trans h.s35 h.s38)) (before (b := b) s15 (lt_trans h.s35 h.s31))
  have x7817 : Xij m b 7 8 < Xij m b 1 7 := lt_trans (crossed (b := b) s78 (lt_trans h.s37 h.s38)) (before (b := b) s17 (lt_trans h.s37 h.s31))
  have x2336 : Xij m b 2 3 < Xij m b 3 6 := lt_trans (crossed (b := b) s23 (lt_trans h.s22 h.s23)) (before (b := b) s36 (lt_trans h.s26 h.s23))
  have x2556 : Xij m b 2 5 < Xij m b 5 6 := lt_trans (crossed (b := b) s25 (lt_trans h.s22 h.s25)) (before (b := b) s56 (lt_trans h.s26 h.s25))
  have x3446 : Xij m b 3 4 < Xij m b 4 6 := lt_trans (crossed (b := b) s34 (lt_trans h.s83 h.s84)) (before (b := b) s46 (lt_trans h.s86 h.s84))
  have x3668 : Xij m b 3 6 < Xij m b 6 8 := lt_trans (crossed (b := b) s36 (lt_trans h.s73 h.s76)) (before (b := b) s68 (lt_trans h.s78 h.s76))
  have x5645 : Xij m b 5 6 < Xij m b 4 5 := lt_trans (crossed (b := b) s56 (lt_trans h.s35 h.s36)) (before (b := b) s45 (lt_trans h.s35 h.s34))
  have x5845 : Xij m b 5 8 < Xij m b 4 5 := lt_trans (crossed (b := b) s58 (lt_trans h.s35 h.s38)) (before (b := b) s45 (lt_trans h.s35 h.s34))
  have x6746 : Xij m b 6 7 < Xij m b 4 6 := lt_trans (crossed (b := b) s67 (lt_trans h.s86 h.s87)) (before (b := b) s46 (lt_trans h.s86 h.s84))
  have x6846 : Xij m b 6 8 < Xij m b 4 6 := lt_trans (crossed (b := b) s68 (lt_trans h.s86 h.s88)) (before (b := b) s46 (lt_trans h.s86 h.s84))
  have x7847 : Xij m b 7 8 < Xij m b 4 7 := lt_trans (crossed (b := b) s78 (lt_trans h.s37 h.s38)) (before (b := b) s47 (lt_trans h.s37 h.s34))
  have x7867 : Xij m b 7 8 < Xij m b 6 7 := lt_trans (crossed (b := b) s78 (lt_trans h.s37 h.s38)) (before (b := b) s67 (lt_trans h.s37 h.s36))
  have d123 : 0 < (-D m b 1 2 3) := (three (b := b) s12 s23).2.2.2.1.mp x2312
  have x2313 : Xij m b 2 3 < Xij m b 1 3 := (three (b := b) s12 s23).2.2.2.2.2.mpr d123
  have d125 : 0 < (-D m b 1 2 5) := (three (b := b) s12 s25).2.2.2.1.mp x2512
  have x1512 : Xij m b 1 5 < Xij m b 1 2 := (three (b := b) s12 s25).2.2.2.2.1.mpr d125
  have d127 : 0 < (D m b 1 2 7) := (three (b := b) s12 s27).1.mp x1227
  have x1217 : Xij m b 1 2 < Xij m b 1 7 := (three (b := b) s12 s27).2.1.mpr d127
  have d134 : 0 < (D m b 1 3 4) := (three (b := b) s13 s34).1.mp x1334
  have d146 : 0 < (D m b 1 4 6) := (three (b := b) s14 s46).1.mp x1446
  have x1416 : Xij m b 1 4 < Xij m b 1 6 := (three (b := b) s14 s46).2.1.mpr d146
  have d156 : 0 < (-D m b 1 5 6) := (three (b := b) s15 s56).2.2.2.1.mp x5615
  have x1615 : Xij m b 1 6 < Xij m b 1 5 := (three (b := b) s15 s56).2.2.2.2.1.mpr d156
  have x5616 : Xij m b 5 6 < Xij m b 1 6 := (three (b := b) s15 s56).2.2.2.2.2.mpr d156
  have d158 : 0 < (-D m b 1 5 8) := (three (b := b) s15 s58).2.2.2.1.mp x5815
  have d178 : 0 < (-D m b 1 7 8) := (three (b := b) s17 s78).2.2.2.1.mp x7817
  have d236 : 0 < (D m b 2 3 6) := (three (b := b) s23 s36).1.mp x2336
  have x2636 : Xij m b 2 6 < Xij m b 3 6 := (three (b := b) s23 s36).2.2.1.mpr d236
  have d256 : 0 < (D m b 2 5 6) := (three (b := b) s25 s56).1.mp x2556
  have d346 : 0 < (D m b 3 4 6) := (three (b := b) s34 s46).1.mp x3446
  have x3436 : Xij m b 3 4 < Xij m b 3 6 := (three (b := b) s34 s46).2.1.mpr d346
  have d368 : 0 < (D m b 3 6 8) := (three (b := b) s36 s68).1.mp x3668
  have x3638 : Xij m b 3 6 < Xij m b 3 8 := (three (b := b) s36 s68).2.1.mpr d368
  have d456 : 0 < (-D m b 4 5 6) := (three (b := b) s45 s56).2.2.2.1.mp x5645
  have x4645 : Xij m b 4 6 < Xij m b 4 5 := (three (b := b) s45 s56).2.2.2.2.1.mpr d456
  have d458 : 0 < (-D m b 4 5 8) := (three (b := b) s45 s58).2.2.2.1.mp x5845
  have d467 : 0 < (-D m b 4 6 7) := (three (b := b) s46 s67).2.2.2.1.mp x6746
  have d468 : 0 < (-D m b 4 6 8) := (three (b := b) s46 s68).2.2.2.1.mp x6846
  have d478 : 0 < (-D m b 4 7 8) := (three (b := b) s47 s78).2.2.2.1.mp x7847
  have d678 : 0 < (-D m b 6 7 8) := (three (b := b) s67 s78).2.2.2.1.mp x7867
  have x1336 : Xij m b 1 3 < Xij m b 3 6 := lt_trans x1334 x3436
  have x1445 : Xij m b 1 4 < Xij m b 4 5 := lt_trans x1446 x4645
  have x2545 : Xij m b 2 5 < Xij m b 4 5 := lt_trans x2556 x5645
  have x3445 : Xij m b 3 4 < Xij m b 4 5 := lt_trans x3446 x4645
  have x2334 : Xij m b 2 3 < Xij m b 3 4 := lt_trans x2313 x1334
  have x1517 : Xij m b 1 5 < Xij m b 1 7 := lt_trans x1512 x1217
  have x1612 : Xij m b 1 6 < Xij m b 1 2 := lt_trans x1615 x1512
  have x1617 : Xij m b 1 6 < Xij m b 1 7 := lt_trans x1615 x1517
  have x2668 : Xij m b 2 6 < Xij m b 6 8 := lt_trans x2636 x3668
  have x3438 : Xij m b 3 4 < Xij m b 3 8 := lt_trans x3436 x3638
  have d126 : 0 < (-D m b 1 2 6) := (three (b := b) s12 s26).2.2.2.2.1.mp x1612
  have d136 : 0 < (D m b 1 3 6) := (three (b := b) s13 s36).1.mp x1336
  have x1636 : Xij m b 1 6 < Xij m b 3 6 := (three (b := b) s13 s36).2.2.1.mpr d136
  have d145 : 0 < (D m b 1 4 5) := (three (b := b) s14 s45).1.mp x1445
  have d167 : 0 < (D m b 1 6 7) := (three (b := b) s16 s67).2.1.mp x1617
  have d234 : 0 < (D m b 2 3 4) := (three (b := b) s23 s34).1.mp x2334
  have d245 : 0 < (D m b 2 4 5) := (three (b := b) s24 s45).2.2.1.mp x2545
  have x2425 : Xij m b 2 4 < Xij m b 2 5 := (three (b := b) s24 s45).2.1.mpr d245
  have d268 : 0 < (D m b 2 6 8) := (three (b := b) s26 s68).1.mp x2668
  have d345 : 0 < (D m b 3 4 5) := (three (b := b) s34 s45).1.mp x3445
  have d348 : 0 < (D m b 3 4 8) := (three (b := b) s34 s48).2.1.mp x3438
  have x1417 : Xij m b 1 4 < Xij m b 1 7 := lt_trans x1416 x1617
  have x1668 : Xij m b 1 6 < Xij m b 6 8 := lt_trans x1636 x3668
  have x2412 : Xij m b 2 4 < Xij m b 1 2 := lt_trans x2425 x2512
  have d124 : 0 < (-D m b 1 2 4) := (three (b := b) s12 s24).2.2.2.1.mp x2412
  have d147 : 0 < (D m b 1 4 7) := (three (b := b) s14 s47).2.1.mp x1417
  have d168 : 0 < (D m b 1 6 8) := (three (b := b) s16 s68).1.mp x1668
  have x5668 : Xij m b 5 6 < Xij m b 6 8 := lt_trans x5616 x1668
  have d568 : 0 < (D m b 5 6 8) := (three (b := b) s56 s68).1.mp x5668
  have eq0 : (-D m b 1 2 4) * (D m b 1 6 7) = (-D m b 1 2 6) * (D m b 1 4 7) + (D m b 1 2 7) * (D m b 1 4 6) := by unfold D; ring
  have less0 : (-D m b 1 2 6) * (D m b 1 4 7) < (-D m b 1 2 4) * (D m b 1 6 7) := eq0.symm ▸ lt_add_of_pos_right _ (mul_pos d127 d146)
  have pos0 : 0 < (-D m b 1 2 6) * (D m b 1 4 7) := mul_pos d126 d147
  have eq1 : (m 4 - m 3) * (D m b 2 3 6) = (m 6 - m 3) * (D m b 2 3 4) + (m 3 - m 2) * (D m b 3 4 6) := by unfold D; ring
  have less1 : (m 6 - m 3) * (D m b 2 3 4) < (m 4 - m 3) * (D m b 2 3 6) := eq1.symm ▸ lt_add_of_pos_right _ (mul_pos (sub_pos.mpr s23) d346)
  have pos1 : 0 < (m 6 - m 3) * (D m b 2 3 4) := mul_pos (sub_pos.mpr s36) d234
  have eq2 : (m 8 - m 4) * (D m b 3 4 5) = (m 4 - m 3) * (-D m b 4 5 8) + (m 5 - m 4) * (D m b 3 4 8) := by unfold D; ring
  have less2 : (m 4 - m 3) * (-D m b 4 5 8) < (m 8 - m 4) * (D m b 3 4 5) := eq2.symm ▸ lt_add_of_pos_right _ (mul_pos (sub_pos.mpr s45) d348)
  have pos2 : 0 < (m 4 - m 3) * (-D m b 4 5 8) := mul_pos (sub_pos.mpr s34) d458
  have eq3 : (D m b 1 4 5) * (D m b 2 3 4) = (-D m b 1 2 4) * (D m b 3 4 5) + (D m b 1 3 4) * (D m b 2 4 5) := by unfold D; ring
  have less3 : (-D m b 1 2 4) * (D m b 3 4 5) < (D m b 1 4 5) * (D m b 2 3 4) := eq3.symm ▸ lt_add_of_pos_right _ (mul_pos d134 d245)
  have pos3 : 0 < (-D m b 1 2 4) * (D m b 3 4 5) := mul_pos d124 d345
  have eq4 : (-D m b 1 5 6) * (-D m b 4 5 8) = (D m b 1 4 5) * (D m b 5 6 8) + (-D m b 1 5 8) * (-D m b 4 5 6) := by unfold D; ring
  have less4 : (D m b 1 4 5) * (D m b 5 6 8) < (-D m b 1 5 6) * (-D m b 4 5 8) := eq4.symm ▸ lt_add_of_pos_right _ (mul_pos d158 d456)
  have pos4 : 0 < (D m b 1 4 5) * (D m b 5 6 8) := mul_pos d145 d568
  have eq5 : (m 6 - m 3) * (D m b 2 6 8) = (m 8 - m 6) * (D m b 2 3 6) + (m 6 - m 2) * (D m b 3 6 8) := by unfold D; ring
  have less5 : (m 8 - m 6) * (D m b 2 3 6) < (m 6 - m 3) * (D m b 2 6 8) := eq5.symm ▸ lt_add_of_pos_right _ (mul_pos (sub_pos.mpr s26) d368)
  have pos5 : 0 < (m 8 - m 6) * (D m b 2 3 6) := mul_pos (sub_pos.mpr s68) d236
  have eq6 : (-D m b 1 2 6) * (D m b 5 6 8) = (-D m b 1 5 6) * (D m b 2 6 8) + (D m b 1 6 8) * (D m b 2 5 6) := by unfold D; ring
  have less6 : (-D m b 1 5 6) * (D m b 2 6 8) < (-D m b 1 2 6) * (D m b 5 6 8) := eq6.symm ▸ lt_add_of_pos_right _ (mul_pos d168 d256)
  have pos6 : 0 < (-D m b 1 5 6) * (D m b 2 6 8) := mul_pos d156 d268
  have eq7 : (D m b 1 4 7) * (-D m b 6 7 8) = (D m b 1 6 7) * (-D m b 4 7 8) + (-D m b 1 7 8) * (-D m b 4 6 7) := by unfold D; ring
  have less7 : (D m b 1 6 7) * (-D m b 4 7 8) < (D m b 1 4 7) * (-D m b 6 7 8) := eq7.symm ▸ lt_add_of_pos_right _ (mul_pos d178 d467)
  have pos7 : 0 < (D m b 1 6 7) * (-D m b 4 7 8) := mul_pos d167 d478
  have eq8 : (m 8 - m 6) * (-D m b 4 7 8) = (m 8 - m 4) * (-D m b 6 7 8) + (m 8 - m 7) * (-D m b 4 6 8) := by unfold D; ring
  have less8 : (m 8 - m 4) * (-D m b 6 7 8) < (m 8 - m 6) * (-D m b 4 7 8) := eq8.symm ▸ lt_add_of_pos_right _ (mul_pos (sub_pos.mpr s78) d468)
  have pos8 : 0 < (m 8 - m 4) * (-D m b 6 7 8) := mul_pos (sub_pos.mpr s48) d678
  have bad := (gm (gm (gm less0 pos0 less1 pos1) (mul_pos pos0 pos1) (gm less2 pos2 less3 pos3) (mul_pos pos2 pos3)) (mul_pos (mul_pos pos0 pos1) (mul_pos pos2 pos3)) (gm (gm less4 pos4 less5 pos5) (mul_pos pos4 pos5) (gm less6 pos6 (gm less7 pos7 less8 pos8) (mul_pos pos7 pos8)) (mul_pos pos6 (mul_pos pos7 pos8))) (mul_pos (mul_pos pos4 pos5) (mul_pos pos6 (mul_pos pos7 pos8))))
  exact (ne_of_lt bad) (by ac_rfl)

theorem noSigns (m b x y : Vec) (h : Signs m b x y) : False := by
  have hv := reverse_gap (lt_trans h.s41 h.s48) (lt_trans h.s08 h.s01)
  rcases lt_trichotomy (m 1) (m 8) with g|g|g
  · exact contradictionOrdered m b x y h g
  · rw [g,sub_self,zero_mul] at hv; exact (lt_irrefl _ hv)
  · exact contradictionOrdered _ _ _ _ (reflected h) (neg_lt_neg g)

/-- No general-position hypothesis. No prescribed slopes, crossing orders,
    determinant signs, or assumption of nonparallelity. -/
theorem sparse_obstruction (F : Fin 8 → Form) (W : Fin 10 → Pt) (P M : Pt)
    (hp : ∀ i, 0 < (F i).val P) (hn : ∀ i, (F i).val M < 0)
    (h : Table F W) : False := by
  have hne : P ≠ M := fun eq => by have t := hp 0; rw [eq] at t; exact (not_lt_of_ge t.le) (hn 0)
  obtain ⟨X,Y,align⟩ := verticalize hne
  choose m b hm using fun i => align (F i) (hn i) (hp i)
  have hd := fun i => sub_pos.mpr (lt_trans (hn i) (hp i))
  let r : ℕ → Fin 8 := fun i => ⟨(i-1)%8,Nat.mod_lt _ (by decide)⟩
  let v : ℕ → Fin 10 := fun i => ⟨i%10,Nat.mod_lt _ (by decide)⟩
  apply noSigns (fun i => m (r i)) (fun i => b (r i)) (fun a => X (W (v a))) (fun a => Y (W (v a)))
  constructor
  · exact fromNeg (hd 0) (hm 0 (W 0)) h.s01
  · exact fromNeg (hd 4) (hm 4 (W 0)) h.s05
  · exact fromNeg (hd 6) (hm 6 (W 0)) h.s07
  · exact fromPos (hd 7) (hm 7 (W 0)) h.s08
  · exact fromNeg (hd 0) (hm 0 (W 1)) h.s11
  · exact fromNeg (hd 1) (hm 1 (W 1)) h.s12
  · exact fromPos (hd 2) (hm 2 (W 1)) h.s13
  · exact fromPos (hd 4) (hm 4 (W 1)) h.s15
  · exact fromNeg (hd 0) (hm 0 (W 2)) h.s21
  · exact fromPos (hd 1) (hm 1 (W 2)) h.s22
  · exact fromNeg (hd 2) (hm 2 (W 2)) h.s23
  · exact fromNeg (hd 4) (hm 4 (W 2)) h.s25
  · exact fromPos (hd 5) (hm 5 (W 2)) h.s26
  · exact fromPos (hd 6) (hm 6 (W 2)) h.s27
  · exact fromPos (hd 7) (hm 7 (W 2)) h.s28
  · exact fromNeg (hd 0) (hm 0 (W 3)) h.s31
  · exact fromNeg (hd 3) (hm 3 (W 3)) h.s34
  · exact fromPos (hd 4) (hm 4 (W 3)) h.s35
  · exact fromNeg (hd 5) (hm 5 (W 3)) h.s36
  · exact fromPos (hd 6) (hm 6 (W 3)) h.s37
  · exact fromNeg (hd 7) (hm 7 (W 3)) h.s38
  · exact fromPos (hd 0) (hm 0 (W 4)) h.s41
  · exact fromNeg (hd 1) (hm 1 (W 4)) h.s42
  · exact fromPos (hd 6) (hm 6 (W 4)) h.s47
  · exact fromNeg (hd 7) (hm 7 (W 4)) h.s48
  · exact fromPos (hd 0) (hm 0 (W 5)) h.s51
  · exact fromNeg (hd 2) (hm 2 (W 5)) h.s53
  · exact fromPos (hd 3) (hm 3 (W 5)) h.s54
  · exact fromPos (hd 6) (hm 6 (W 5)) h.s57
  · exact fromPos (hd 2) (hm 2 (W 6)) h.s63
  · exact fromNeg (hd 4) (hm 4 (W 6)) h.s65
  · exact fromPos (hd 6) (hm 6 (W 6)) h.s67
  · exact fromPos (hd 2) (hm 2 (W 7)) h.s73
  · exact fromNeg (hd 5) (hm 5 (W 7)) h.s76
  · exact fromPos (hd 7) (hm 7 (W 7)) h.s78
  · exact fromPos (hd 0) (hm 0 (W 8)) h.s81
  · exact fromPos (hd 2) (hm 2 (W 8)) h.s83
  · exact fromNeg (hd 3) (hm 3 (W 8)) h.s84
  · exact fromPos (hd 5) (hm 5 (W 8)) h.s86
  · exact fromNeg (hd 6) (hm 6 (W 8)) h.s87
  · exact fromNeg (hd 7) (hm 7 (W 8)) h.s88
  · exact fromPos (hd 0) (hm 0 (W 9)) h.s91
  · exact fromPos (hd 1) (hm 1 (W 9)) h.s92
  · exact fromPos (hd 3) (hm 3 (W 9)) h.s94
  · exact fromNeg (hd 4) (hm 4 (W 9)) h.s95
  · exact fromNeg (hd 6) (hm 6 (W 9)) h.s97
end MRCN.Obstruction
