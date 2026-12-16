module
public import P.ResidueBoxFamilies.BoxSideParameters.SideN2
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.EqEqNTheory_2

open ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

theorem powBoundInProof_402 {x T s k : ℝ} {padicIntDistinct : ℕ} (hT : x ^ padicIntDistinct ≤ T) (hx : 1 ≤ x) (hs : 0 < s)
    (hk : k ≤ padicIntDistinct * s) : T ^ (-s) ≤ x ^ (-k) := by
  have hx0 : 0 < x := by linarith
  have hT0Impl : 0 < T := lt_of_lt_of_le (pow_pos hx0 padicIntDistinct) hT
  rw [Real.rpow_neg hT0Impl.le, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 k) (powBoundInProof_200 hT hx hs hk)

theorem powBoundInProof_1804 {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx z) (Real.rpow_le_rpow hx.le hxy hz)

theorem powIdentity_696 {x u v w : ℝ} (hx : 0 < x) (h : u + v = w) : x ^ u * x ^ v = x ^ w := by
  rw [← Real.rpow_add hx, h]

end ArtinLSeries.RampProfiles.NSideTheory.EqEqNTheory_2

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

open ArtinLSeries.RampProfiles.NSideTheory.EqEqNTheory_2

set_option maxHeartbeats 800000 in
theorem sideBound_7 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      (toFunFinsupp C A r N₀ κ hOneNeZero T o ε ≤ 1 / 4) ∧
      (toFunFinsupp C A r N₀ κ hOneNeZero T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2) ∧
      (eSImpl C A r N₀ κ hOneNeZero T o ε ≤ 1) ∧
      (10 * eSImpl C A r N₀ κ hOneNeZero T o ε + artinLSeries_36 T ≤ subringMvPolynomial_2 * ε + x ^ (-(A₁ / 3))) ∧
      (10 * zMod_16 C A r N₀ κ hOneNeZero T o δ + artinLSeries_36 T ≤ subringMvPolynomial_2 * δ + x ^ (-(A₁ / 3))) ∧
      (C * sqrtInProof_12 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + artinLSeries_36 T ≤ x ^ (-(A₁ / 3))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈(3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|depInProof_5 C A₁ a| + |A₁| + 6)⌉₊, ?_⟩
  intro padicIntDistinct algebraMapInProof_149 B
  by_cases hValuePos_4 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.hValuePos_18 hValuePos_4⟩
  obtain ⟨hSideBound_22, hSideBound_11⟩ := sideBound C cp ϑ A₁ a
  obtain ⟨hLogBound_130, hLogBound_131⟩ := logBound_97 (8 * C ^ 2) ϑ hValuePos_4
  refine ⟨max (max hSideBound_22 hLogBound_130) (10 ^ 9 * |C| ^ 9 + 2), ?_⟩
  intro x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 w
    T hh Y E ρ o ε U δ hw
  have hxa : hSideBound_22 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : hLogBound_130 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : 10 ^ 9 * |C| ^ 9 + 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hSide_9, hSide_14, hSide_17, hSide_37, hSide_27, hSide_42, -, -, -, -, hSide_44, -, -, -, hnx, hAddNeZero, -, -, -, -⟩ :=
    hSideBound_11 x hxa η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 w
  obtain ⟨hLogLePow_17, realInProof_80, -⟩ := hLogBound_131 x hxb
  have hC : 1 ≤ C := h0.hOneLeC
  have hC0Impl : 0 ≤ C := by linarith
  have hA₁ : 20 ≤ A₁ := h0.hLe_31
  have hx1 : 1 ≤ x := h0.hOneLeX
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg hC0Impl] at hxc
  have hPowEqMulNonneg_2 : C ≤ C ^ 2 := by nlinarith [mul_nonneg hC0Impl (sub_nonneg.2 hC)]
  have hPowEqMulNonneg_15 : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  have hPowEqMulNonneg_16 : C ^ 3 ≤ C ^ 4 := by nlinarith [mul_nonneg (pow_nonneg hC0Impl 3) (sub_nonneg.2 hC)]
  have hPowEqPowLePowRight_124 : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have hAlgebraMapNeMapZero : 0 ≤ C ^ 2 := sq_nonneg C
  have hTDistinct : 0 ≤ C ^ 3 := pow_nonneg hC0Impl 3
  have hxC : 10 ^ 9 * C ^ 3 ≤ x := by linarith
  have ha1Impl : 0 ≤ hasDerivAtGtAeval a := by unfold hasDerivAtGtAeval; have := le_max_right a 4; linarith
  have hAsIdealIffValuation : 0 ≤ depInProof_5 C A₁ a := by
    unfold depInProof_5
    have : 0 ≤ 200 * C * hasDerivAtGtAeval a * (kkImpl C A₁ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0Impl) ha1Impl) (by positivity)
    linarith
  have hDepIdentity_12 : (3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|depInProof_5 C A₁ a| + |A₁| + 6) ≤ padicIntDistinct :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast algebraMapInProof_149)
  rw [abs_of_nonneg hAsIdealIffValuation, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁),
    show (3 : ℝ) ^ 9 = 19683 by norm_num] at hDepIdentity_12
  have hT : x ^ padicIntDistinct ≤ T := hw.tEqLeSelfPowLe
  have hT0Impl : 0 < T := lt_of_lt_of_le (pow_pos hx0 padicIntDistinct) hT
  have hε0 : 0 ≤ ε := hw.hValueNonneg_6
  have hValueNonneg : 0 ≤ δ := hw.hValueNonneg_8
  have hONonneg_2 : 0 ≤ o := hw.hONonneg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (-(A₁ + 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (-(A₁ / 3)) := ⟨_, rfl⟩
  rw [← hQ]
  have hq0Impl : 0 ≤ q := by rw [hq]; exact (Real.rpow_pos_of_pos hx0 _).le
  have hAevalGtElim : 0 ≤ Q := by rw [hQ]; exact (Real.rpow_pos_of_pos hx0 _).le
  have hQ1Impl : Q ≤ 1 := by rw [hQ]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hq4 : q * x ^ 4 ≤ Q := by
    rw [hq, hQ, ← Real.rpow_natCast,
      powIdentity_696 hx0 (show -(A₁ + 4) + ((4 : ℕ) : ℝ) = -A₁ by push_cast; ring)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have realInProof_66 : q * x ^ 8 ≤ 1 := by
    rw [hq, ← Real.rpow_natCast,
      powIdentity_696 hx0 (show -(A₁ + 4) + ((8 : ℕ) : ℝ) = 4 - A₁ by push_cast; ring)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hPowLeX_3 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hxq : x * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hPowLeX_3 hq0Impl]
  have hK : 10 ^ 9 * C ^ 3 * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hxC hq0Impl]
  have hE1 : artinLSeries_36 T ≤ q := by
    rw [hq]; unfold artinLSeries_36
    exact powBoundInProof_402 hT hx1 (by norm_num) (by norm_num; linarith)
  have hUnfoldIdentity_9 : 0 ≤ artinLSeries_36 T := by unfold artinLSeries_36; exact (Real.rpow_pos_of_pos hT0Impl _).le
  have ho : o ≤ x ^ (-(depInProof_5 C A₁ a + A₁ + 6)) :=
    le_trans hw.powBoundInProof_47 (powBoundInProof_402 hT hx1 (by norm_num) (by linarith))
  have hPowLeT_3 : T ^ (-(9 / 10 : ℝ)) ≤ x ^ (-(A₁ + 6)) :=
    powBoundInProof_402 hT hx1 (by norm_num) (by linarith)
  have powLePowIffRightOfLtOne : T⁻¹ ≤ x ^ (-(depInProof_5 C A₁ a + A₁ + 4)) := by
    have := powBoundInProof_402 (s := 1) (k := depInProof_5 C A₁ a + A₁ + 4) hT hx1 (by norm_num)
      (by linarith)
    rwa [Real.rpow_neg_one] at this
  have hDepIdentity_23 : hOneNeZero ≤ x ^ depInProof_5 C A₁ a := hSide_17.trans (hSide_37.trans hSide_27)
  have hP1 : 1 ≤ x ^ depInProof_5 C A₁ a := Real.one_le_rpow hx1 hAsIdealIffValuation
  have hDepIdentity_16 : (N₀ : ℝ) * κ ≤ x ^ depInProof_5 C A₁ a := by push_cast at hSide_42; linarith
  have hsq : Real.sqrt ((N₀ : ℝ) * κ) ≤ x ^ depInProof_5 C A₁ a := by
    calc Real.sqrt ((N₀ : ℝ) * κ) ≤ Real.sqrt ((x ^ depInProof_5 C A₁ a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = x ^ depInProof_5 C A₁ a := Real.sqrt_sq (by linarith)
  have hN' : (N' : ℝ) ≤ x ^ depInProof_5 C A₁ a := hSide_44.trans hSide_27
  have hSqrtEqBy_24 : 0 ≤ sqrtInProof_7 N₀ κ T o := by
    unfold sqrtInProof_7
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hONonneg_2) (Real.rpow_pos_of_pos hT0Impl _).le
  have hSqrtEqBy_7 : sqrtInProof_7 N₀ κ T o ≤ 2 * x ^ (-(A₁ + 6)) := by
    unfold sqrtInProof_7
    have h1 : Real.sqrt ((N₀ : ℝ) * κ) * o ≤ x ^ depInProof_5 C A₁ a * x ^ (-(depInProof_5 C A₁ a + A₁ + 6)) :=
      mul_le_mul hsq ho hONonneg_2 (by linarith)
    rw [powIdentity_696 hx0 (show depInProof_5 C A₁ a + -(depInProof_5 C A₁ a + A₁ + 6) = -(A₁ + 6) by ring)] at h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMulIdentity_377 : (2 : ℝ) * r ≤ n := by exact_mod_cast hAddNeZero
  have hr : (r : ℝ) ≤ x := by linarith
  have hr2Impl : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hx2 : x ^ 2 * x ^ (-(A₁ + 6)) = q := by
    rw [hq, ← Real.rpow_natCast,
      powIdentity_696 hx0 (show ((2 : ℕ) : ℝ) + -(A₁ + 6) = -(A₁ + 4) by push_cast; ring)]
  have hSqrtEqMulNonneg_3 : 0 ≤ (r : ℝ) ^ 2 * sqrtInProof_7 N₀ κ T o := mul_nonneg (sq_nonneg _) hSqrtEqBy_24
  have hO : (r : ℝ) ^ 2 * sqrtInProof_7 N₀ κ T o ≤ 2 * q := by
    have := mul_le_mul hr2Impl hSqrtEqBy_7 hSqrtEqBy_24 (sq_nonneg x)
    linarith
  have hA : A = A₁ + 4 := w.singleIdentity_29
  have hSide : x ≤ hOneNeZero := hSide_9.trans hSide_14
  have hG0Impl : 0 ≤ hOneNeZero ^ (-A) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : hOneNeZero ^ (-A) ≤ q := by rw [hA, hq]; exact powBoundInProof_1804 hx0 hSide (by linarith)
  have hPowEqLeTrans_14 : T⁻¹ ≤ q :=
    powLePowIffRightOfLtOne.trans (by rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have cardInProof_125 : (N' : ℝ) * T⁻¹ ≤ q := by
    have := mul_le_mul hN' powLePowIffRightOfLtOne (inv_nonneg.2 hT0Impl.le) (by linarith)
    rw [powIdentity_696 hx0 (show depInProof_5 C A₁ a + -(depInProof_5 C A₁ a + A₁ + 4) = -(A₁ + 4) by ring)] at this
    rw [hq]; exact this
  have hLogLeAdd_2 : 8 * C ^ 2 * Real.log x ^ 6 ≤ n := hLogLePow_17.trans h0.hNBound
  have hLogNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogEqOneLePow : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
  have hValueNonneg_117 : 0 ≤ Real.log x ^ 6 := pow_nonneg hLogNonneg 6
  have hPowEqMulLeMulOfNonnegLeft : 8 * C ^ 2 ≤ n := by linarith [mul_le_mul_of_nonneg_left hLogEqOneLePow (by positivity : (0 : ℝ) ≤ 8 * C ^ 2)]
  have hnpos : (0 : ℝ) < n := by linarith
  have isNilpotentInProof_21 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have hMulLeOfLeOneLeftIdentity := hw.cardDepLe
    rw [Real.rpow_neg hn0Impl, Real.rpow_two] at hMulLeOfLeOneLeftIdentity
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hMulLeOfLeOneLeftIdentity (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have hValueNonneg_48 : 64 * (C ^ 4 * ε) ≤ 1 := by
    have hMDivisibility : 64 * C ^ 4 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hPowEqMulLeMulOfNonnegLeft 2
      have e : (8 * C ^ 2) ^ 2 = 64 * C ^ 4 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_right hMDivisibility hε0]
  have hCf : 10 * C ^ 3 ≤ subringMvPolynomial_2 := by
    rw [w.hProdGtIdentity]; unfold prodGt
    have h1 : 0 ≤ 100 * C ^ 4 * (1 / cp) := mul_nonneg (by positivity) (one_div_pos.2 h0.hCpPos).le
    have h2 : (0 : ℝ) ≤ (ofNatCond C : ℝ) := Nat.cast_nonneg _
    have e : 100 * C ^ 4 * (1 + 1 / cp) = 100 * C ^ 4 + 100 * C ^ 4 * (1 / cp) := by ring
    linarith
  have heU : toFunFinsupp C A r N₀ κ hOneNeZero T o ε
      = C ^ 2 * ε + C * artinLSeries_36 T + C * ((r : ℝ) ^ 2 * sqrtInProof_7 N₀ κ T o) + hOneNeZero ^ (-A) := by
    unfold toFunFinsupp; ring
  have triMapIntCastEq : eSImpl C A r N₀ κ hOneNeZero T o ε = C ^ 3 * ε + C ^ 2 * artinLSeries_36 T
      + C ^ 2 * ((r : ℝ) ^ 2 * sqrtInProof_7 N₀ κ T o) + C * hOneNeZero ^ (-A) + C * artinLSeries_36 T := by
    unfold eSImpl toFunFinsupp; ring
  have hdSImpl : zMod_16 C A r N₀ κ hOneNeZero T o δ = C ^ 3 * δ + C ^ 2 * artinLSeries_36 T
      + C ^ 2 * ((r : ℝ) ^ 2 * sqrtInProof_7 N₀ κ T o) + C * hOneNeZero ^ (-A) + C * artinLSeries_36 T := by
    unfold zMod_16; ring
  have p1 := mul_le_mul_of_nonneg_left hE1 hC0Impl
  have p2 := mul_le_mul_of_nonneg_left hO hC0Impl
  have p3Impl := mul_le_mul_of_nonneg_left hE1 hAlgebraMapNeMapZero
  have primrecGtPair := mul_le_mul_of_nonneg_left hO hAlgebraMapNeMapZero
  have primrecGt := mul_le_mul_of_nonneg_left hG hC0Impl
  have mulVecAddMulVecSmul := mul_le_mul_of_nonneg_right hPowEqMulNonneg_2 hq0Impl
  have baseInProof := mul_le_mul_of_nonneg_right hPowEqMulNonneg_15 hq0Impl
  have powBoundInProof_23 := mul_le_mul_of_nonneg_right hC hq0Impl
  have hSqrtEqMulNonneg_2 := mul_le_mul_of_nonneg_right hPowEqMulNonneg_16 hε0
  have hLowerIdentity := mul_le_mul_of_nonneg_right (hPowEqMulNonneg_15.trans hPowEqMulNonneg_16) hε0
  have p11 := mul_le_mul_of_nonneg_right hCf hε0
  have nonnegativeIdentity_3 := mul_le_mul_of_nonneg_right hCf hValueNonneg
  have hNonnegativeEqKey := mul_le_mul_of_nonneg_right hPowEqMulNonneg_16 hValueNonneg
  have he0 : 0 ≤ toFunFinsupp C A r N₀ κ hOneNeZero T o ε := by
    rw [heU]
    have := mul_nonneg hAlgebraMapNeMapZero hε0; have := mul_nonneg hC0Impl hUnfoldIdentity_9; have := mul_nonneg hC0Impl hSqrtEqMulNonneg_3
    linarith
  have heB : toFunFinsupp C A r N₀ κ hOneNeZero T o ε ≤ C ^ 2 * ε + 4 * (C * q) := by rw [heU]; linarith
  have hLogLeLx : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hLogEqPowLePowLeft : Real.log x ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ hLogNonneg hLogLeLx 6
  have hSide_2 : (n : ℝ) ≤ x := by linarith
  have heqs : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [w.eq_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hl2Impl : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by have := Real.log_two_lt_d9; norm_num at this; linarith⟩
  have hS : ((eq' : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    have h1 : (eq' : ℝ) * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
      have := h0.distBoundBound
      have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right (Nat.cast_nonneg _) hl2Impl.2
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eq') hl2Impl.1) h1 2
    calc _ ≤ (2 * n * Real.log x ^ 3) ^ 2 := h2
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h32 : 32 * C ≤ x := by linarith
  have hltImpl : (n : ℝ) * Real.log x ^ 6 ≤ x ^ 7 := by
    have := mul_le_mul hSide_2 hLogEqPowLePowLeft hValueNonneg_117 hx0.le
    calc _ ≤ x * x ^ 6 := this
      _ = x ^ 7 := by ring
  have finsuppSingle_53 : 32 * C * q * ((n : ℝ) * Real.log x ^ 6) ≤ 1 := by
    have k := mul_le_mul h32 (mul_le_mul_of_nonneg_left hltImpl hq0Impl)
      (mul_nonneg hq0Impl (mul_nonneg hn0Impl hValueNonneg_117)) hx0.le
    have e : x * (q * x ^ 7) = q * x ^ 8 := by ring
    linarith
  have hEqEqBy : toFunFinsupp C A r N₀ κ hOneNeZero T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have k1Impl : toFunFinsupp C A r N₀ κ hOneNeZero T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2
        ≤ toFunFinsupp C A r N₀ κ hOneNeZero T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg he0 hn0Impl)
    have k2Impl : toFunFinsupp C A r N₀ κ hOneNeZero T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        ≤ (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heB hn0Impl)
      positivity
    have k3 : (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
        ≤ 1 * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6)) :=
      mul_le_mul_of_nonneg_right isNilpotentInProof_21 (by positivity)
    have k4 := mul_le_mul_of_nonneg_right hLogLeAdd_2 hn0Impl
    have k5 := mul_le_mul_of_nonneg_right finsuppSingle_53 (sq_nonneg (n : ℝ))
    have k6 : (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        = (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
          + (32 * C * q * ((n : ℝ) * Real.log x ^ 6)) * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  have hd1Impl : C * sqrtInProof_12 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + artinLSeries_36 T
      = C ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt (x ^ (-A₁))) + C ^ 3 * ((r : ℝ) ^ 2 * sqrtInProof_7 N₀ κ T o)
        + 2 * (C ^ 2 * artinLSeries_36 T) + C ^ 3 * T⁻¹ + C ^ 3 * ((N' : ℝ) * T⁻¹) + artinLSeries_36 T := by
    unfold sqrtInProof_12; simp only [div_eq_mul_inv]; ring
  have hs : Real.sqrt (x ^ (-A₁)) = x ^ (-A₁ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hr' : (r : ℝ) ≤ x ^ (0.95 : ℝ) / 2 := by have := h0.addBound_6; linarith
  have hr3Impl : (r : ℝ) ^ 3 ≤ x ^ (2.85 : ℝ) / 8 := by
    have := pow_le_pow_left₀ hr0 hr' 3
    have e : (x ^ (0.95 : ℝ) / 2) ^ 3 = x ^ (2.85 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.95 : ℝ)) 3, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have hCoeffEqConstantCoeff : x ^ (2.85 : ℝ) * x ^ (-A₁ / 2) ≤ Q * x ^ (-(1 / 3 : ℝ)) := by
    rw [hQ, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  have hu0 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hu3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have toIntegerInProof : 1000 * C ^ 3 ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hu0.le
    rw [hu3]
    have e : (1000 * C ^ 3) ^ 3 = 10 ^ 9 * C ^ 9 := by ring
    rw [e]; linarith
  have hvImpl : C ^ 3 * x ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have hs0 : 0 ≤ x ^ (-A₁ / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have m1 : C ^ 3 * ((r : ℝ) ^ 3 * x ^ (-A₁ / 2)) ≤ C ^ 3 * (x ^ (2.85 : ℝ) / 8 * x ^ (-A₁ / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr3Impl hs0) hTDistinct
  have prodEqMul := mul_le_mul_of_nonneg_left hCoeffEqConstantCoeff hTDistinct
  have maxLeMaxRightMap := mul_le_mul_of_nonneg_left hvImpl hAevalGtElim
  have q1Impl := mul_le_mul_of_nonneg_left hO hTDistinct
  have q3Impl := mul_le_mul_of_nonneg_left hPowEqLeTrans_14 hTDistinct
  have q4Impl := mul_le_mul_of_nonneg_left cardInProof_125 hTDistinct
  refine ⟨?_, hEqEqBy, ?_, ?_, ?_, ?_⟩
  · rw [heU]; linarith
  · rw [triMapIntCastEq]; linarith
  · rw [triMapIntCastEq]; linarith
  · rw [hdSImpl]; linarith
  · rw [hd1Impl, hs]; linarith

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
