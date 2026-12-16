module
public import P.ResidueBoxFamilies.BoxSideParameters.SideN2
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

namespace EqEqNTheory

theorem sMemEval (h T M x N' N'' P Q m e e2 hMap_4 hMap_6 inrInl l2Impl : ℝ) (hx : 10 ^ 11 ≤ x) (hM1 : 1 ≤ M)
    (hkeyImpl : M ^ 2 * x ^ 7 ≤ T) (hh : 0 ≤ h) (isPreconnectedInProof_12 : inrInl ≤ h) (hN' : N' ≤ M) (hValueNonneg_61 : 0 ≤ N')
    (hNLeM : N'' ≤ M) (hNNonneg_2 : 0 ≤ N'') (hP : P ≤ M) (hP0 : 0 ≤ P) (hQ : Q ≤ M) (hAevalGtElim : 0 ≤ Q)
    (hm : m ≤ x) (hm0 : 0 ≤ m) (he : e ≤ x) (he0 : 0 ≤ e) (he2Impl : e2 ≤ x) (hE2Nonneg : 0 ≤ e2)
    (hl : 0 ≤ l2Impl) (hl1Impl : l2Impl ≤ 1) (hHahnSeriesIdentity : hMap_4 ≤ 5 * x ^ 5) (hOneIdentity_12 : hMap_6 ≤ 6 * x ^ 6) :
    (N' * (h * P * m * (e * l2Impl) + h * P * hMap_4 + inrInl) ≤ h * T / 2) ∧
    (h * Q * m * (e2 * l2Impl) + h * Q * hMap_6 ≤ h * T) ∧
    (N'' * (10 * (h * Q * m * (e2 * l2Impl) + h * Q * hMap_6 + inrInl)) ≤ h * T ^ 2 / 10 ^ 9) := by
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have x0 : (0 : ℝ) ≤ x := le_trans zero_le_one x1
  have M0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  have hPowEqOneLeMulOfOneLeOfOneLe_9 : 1 ≤ M * x ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ x1)
  have hPowEqOneLeMulOfOneLeOfOneLe_7 : 1 ≤ M ^ 2 * x ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have hPowEqOneLeMulOfOneLeOfOneLe_13 : 1 ≤ M ^ 2 * x ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have T1 : 1 ≤ T := hPowEqOneLeMulOfOneLeOfOneLe_13.trans hkeyImpl
  have hPowEqBy_775 : x * x ≤ x ^ 6 := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  have hPowEqPowLePowRight_165 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
  have hHDvdM : 0 ≤ h * M := mul_nonneg hh M0
  have hScInProof_4 : 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ T := by
    calc 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ x * (M ^ 2 * x ^ 6) :=
          mul_le_mul_of_nonneg_right hx (le_trans zero_le_one hPowEqOneLeMulOfOneLeOfOneLe_7)
      _ = M ^ 2 * x ^ 7 := by ring
      _ ≤ T := hkeyImpl
  have hPolynomialGtAlgebraMap : 0 ≤ h * (M ^ 2 * x ^ 6) := mul_nonneg hh (le_trans zero_le_one hPowEqOneLeMulOfOneLeOfOneLe_7)
  have hLogHeightEqFinrank : 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) ≤ h * T := by
    calc 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) = h * (10 ^ 11 * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hScInProof_4 hh
  have hMem_31 : h * (M * x ^ 6) ≤ h * (M ^ 2 * x ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero)
      (pow_nonneg x0 6)) hh
  have hTT : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ T1 two_ne_zero) hh
  have el : e * l2Impl ≤ x := (mul_le_of_le_one_right he0 hl1Impl).trans he
  have subringEqFromBlocks_2 : 0 ≤ e * l2Impl := mul_nonneg he0 hl
  have hMulEqMulLeOfLeOneRight : e2 * l2Impl ≤ x := (mul_le_of_le_one_right hE2Nonneg hl1Impl).trans he2Impl
  have hMulEqMulNonneg_87 : 0 ≤ e2 * l2Impl := mul_nonneg hE2Nonneg hl
  have hMellinEqIoi : m * (e * l2Impl) ≤ x * x := mul_le_mul hm el subringEqFromBlocks_2 x0
  have hMulEqMulLeMul_6 : m * (e2 * l2Impl) ≤ x * x := mul_le_mul hm hMulEqMulLeOfLeOneRight hMulEqMulNonneg_87 x0
  have i1Impl : h * P * m * (e * l2Impl) ≤ h * (M * x ^ 6) := by
    calc h * P * m * (e * l2Impl) = (h * P) * (m * (e * l2Impl)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) hMellinEqIoi (mul_nonneg hm0 subringEqFromBlocks_2) hHDvdM
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left hPowEqBy_775 hHDvdM
      _ = h * (M * x ^ 6) := by ring
  have i2Impl : h * P * hMap_4 ≤ 5 * (h * (M * x ^ 6)) := by
    calc h * P * hMap_4 ≤ h * P * (5 * x ^ 5) := mul_le_mul_of_nonneg_left hHahnSeriesIdentity (mul_nonneg hh hP0)
      _ ≤ h * M * (5 * x ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) (by linarith)
            (mul_nonneg (by norm_num) (pow_nonneg x0 5)) hHDvdM
      _ = 5 * (h * (M * x ^ 6)) := by ring
  have i3Impl : inrInl ≤ h * (M * x ^ 6) := isPreconnectedInProof_12.trans (le_mul_of_one_le_right hh hPowEqOneLeMulOfOneLeOfOneLe_9)
  have hI : h * P * m * (e * l2Impl) + h * P * hMap_4 + inrInl ≤ 7 * (h * (M * x ^ 6)) := by linarith
  have hI0 : 0 ≤ 7 * (h * (M * x ^ 6)) := by
    have := mul_nonneg hh (le_trans zero_le_one hPowEqOneLeMulOfOneLeOfOneLe_9); linarith
  have j1Impl : h * Q * m * (e2 * l2Impl) ≤ h * (M * x ^ 6) := by
    calc h * Q * m * (e2 * l2Impl) = (h * Q) * (m * (e2 * l2Impl)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hh) hMulEqMulLeMul_6 (mul_nonneg  hm0 hMulEqMulNonneg_87) hHDvdM
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left hPowEqBy_775 hHDvdM
      _ = h * (M * x ^ 6) := by ring
  have j2Impl : h * Q * hMap_6 ≤ 6 * (h * (M * x ^ 6)) := by
    calc h * Q * hMap_6 ≤ h * Q * (6 * x ^ 6) := mul_le_mul_of_nonneg_left hOneIdentity_12 (mul_nonneg hh hAevalGtElim)
      _ ≤ h * M * (6 * x ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hh)
            (mul_nonneg (by norm_num) (pow_nonneg x0 6))
      _ = 6 * (h * (M * x ^ 6)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc N' * (h * P * m * (e * l2Impl) + h * P * hMap_4 + inrInl) ≤ N' * (7 * (h * (M * x ^ 6))) :=
          mul_le_mul_of_nonneg_left hI hValueNonneg_61
      _ ≤ M * (7 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hN' hI0
      _ = 7 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T / 2 := by linarith
  · linarith
  · have hJImpl : 10 * (h * Q * m * (e2 * l2Impl) + h * Q * hMap_6 + inrInl) ≤ 80 * (h * (M * x ^ 6)) := by linarith
    calc N'' * (10 * (h * Q * m * (e2 * l2Impl) + h * Q * hMap_6 + inrInl)) ≤ N'' * (80 * (h * (M * x ^ 6)))  :=
          mul_le_mul_of_nonneg_left hJImpl hNNonneg_2
      _ ≤ M * (80 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hNLeM (by linarith)
      _ = 80 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T ^ 2 / 10 ^ 9 := by linarith

end EqEqNTheory

theorem sideBound_9 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      ((N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * (r + 1)) * artinLSeries_9 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2) ∧
      (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) ≤ h * T) ∧
      ((N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
        h * T ^ 2 / 10 ^ 9) := by
  intro C cp ϑ A₁ a c
  obtain ⟨x₀, hx₀⟩ := sideBound C cp ϑ A₁ a
  refine ⟨max c ⌈2 * depInProof_5 C A₁ a + 7⌉₊, ?_⟩
  intro padicIntDistinct algebraMapInProof_149 B
  refine ⟨max x₀ (10 ^ 11), ?_⟩
  intro x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, -, -, -, hPowEqPowPos_2, -, -, -, hLeTransIdentity_28, hNInProof_24, hNInProof_21, hNInProof_17, evalAeval_9, hCardBound_12, hNInProof_16, -, -, hMLeR_2, hValueNonneg_34, hNInProof_12⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃
      carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw
  have hPowEqLeTrans_31 : (10 : ℝ) ^ 11 ≤ x := le_trans (le_max_right _ _) hx
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hPowEqLeTrans_31
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one x1
  have hC0Impl : (0 : ℝ) ≤ C := le_trans zero_le_one h0.hOneLeC
  have hp0 : 0 ≤ depInProof_5 C A₁ a := by
    unfold depInProof_5 hasDerivAtGtAeval
    have h1 : (0 : ℝ) ≤ max a 4 + 2 := by have := le_max_right a 4; linarith
    have h3 : (0 : ℝ) ≤ (kkImpl C A₁ : ℝ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) hC0Impl) h1) h3
    linarith [h0.hLe_31]
  have hM1 : 1 ≤ x ^ depInProof_5 C A₁ a := Real.one_le_rpow x1 hp0
  have coefficientNormInProof : (1 : ℝ) ≤ T := (one_le_pow₀ x1).trans hW.tEqLeSelfPowLe
  have isPreconnectedInProof_12 : T ^ c ≤ h := (pow_le_pow_right₀ coefficientNormInProof (le_of_max_le_left algebraMapInProof_149)).trans hW.hPowLeH
  have hh : 0 ≤ h := le_trans (pow_nonneg (le_trans zero_le_one coefficientNormInProof) c) isPreconnectedInProof_12
  have hkeyImpl : (x ^ depInProof_5 C A₁ a) ^ 2 * x ^ 7 ≤ T := by
    have e1 : x ^ (2 * depInProof_5 C A₁ a + 7) = (x ^ depInProof_5 C A₁ a) ^ 2 * x ^ 7 := by
      rw [show 2 * depInProof_5 C A₁ a + 7 = depInProof_5 C A₁ a + depInProof_5 C A₁ a + ((7 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add x0, Real.rpow_add x0, Real.rpow_natCast]
      ring
    have e2 : x ^ (2 * depInProof_5 C A₁ a + 7) ≤ x ^ ((⌈2 * depInProof_5 C A₁ a + 7⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    have e4 : x ^ ⌈2 * depInProof_5 C A₁ a + 7⌉₊ ≤ x ^ padicIntDistinct := pow_le_pow_right₀ x1 (le_of_max_le_right algebraMapInProof_149)
    rw [← e1]
    exact (e2.trans (Real.rpow_natCast x _).le).trans (e4.trans hW.tEqLeSelfPowLe)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos x0 _) h0.hNBound
  have hn1 : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by rintro rfl; norm_num at hnpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hnx : (n : ℝ) ≤ x := by linarith
  have hmxImpl : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.natAbsLeSubgroup
    linarith
  have heq : (eq' : ℝ) ≤ x := by
    have : (eq' : ℝ) ≤ side := by rw [hw.eq_eq]; exact_mod_cast Nat.sub_le side (4 * n)
    linarith
  have hLogEqMulNonneg_10 : (eq₂ : ℝ) ≤ x := by
    have : (eq₂ : ℝ) ≤ eq' := by rw [hw.hEqIdentity]; exact_mod_cast Nat.sub_le eq' n
    linarith
  have hAlgebraMapNeZero : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hε0 : 0 ≤ ε := hW.hValueNonneg_6
  have hSubMemPow : ε ≤ 1 := hW.cardDepLe.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  have logBound_56 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by norm_num)
  have hX1 : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
    unfold X₁
    have hCr : C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ x := by
      calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left hMLeR_2 hC0Impl
        _ = 4 * C / cp := by ring
        _ ≤ x := hNInProof_12
    have t0 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
    have t1 : ε * n ≤ x := by
      calc ε * n ≤ 1 * x := mul_le_mul hSubMemPow hnx (Nat.cast_nonneg n) zero_le_one
        _ = x := one_mul x
    have hslImpl : (side : ℝ) * Real.log 2 ≤ x :=
      (mul_le_of_le_one_right (Nat.cast_nonneg side) hl1Impl).trans hCardBound_12
    have t2 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hAlgebraMapNeZero) hslImpl 2
    have t3Impl : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x * x ^ 2 := mul_le_mul t1 t2 (sq_nonneg _) x0.le
    have univPiFinset : x * x ^ 2 = x ^ 3 := by ring
    have hE : E ≤ x ^ 3 := hW.ackBound_10.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 3)
    have hPowEqOneLePow_51 : 1 ≤ x ^ 3 := one_le_pow₀ x1
    have hb : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by linarith
    have hb0Impl : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      have := hW.hENonneg; have := sq_nonneg (n : ℝ); linarith
    calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)
        ≤ x * (4 * x ^ 3) := mul_le_mul hCr hb hb0Impl x0.le
      _ = 4 * x ^ 4 := by ring
  have hValuePos_32 : ∀ X Z : ℝ, X ≤ Z → 0 ≤ Z → artinLSeries_9 C n X ≤ x * (Z + x ^ 2) := by
    intro X Z hXZ hZImpl
    unfold artinLSeries_9
    calc C * (X + (n : ℝ) ^ 2) ≤ C * (Z + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hC0Impl
      _ ≤ x * (Z + x ^ 2) := mul_le_mul_of_nonneg_right hValueNonneg_34 (add_nonneg hZImpl (sq_nonneg x))
  have hHahnSeriesIdentity : artinLSeries_9 C n (X₁ C n m r side E ε) ≤ 5 * x ^ 5 := by
    have h1 := hValuePos_32 _ _ hX1 (mul_nonneg (by norm_num) (pow_nonneg x0.le 4))
    have h2 : x * (4 * x ^ 4 + x ^ 2) = 4 * x ^ 5 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hOneIdentity_12 : artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) ≤ 6 * x ^ 6 := by
    have h1 := hValuePos_32 _ _ hHahnSeriesIdentity (mul_nonneg (by norm_num) (pow_nonneg x0.le 5))
    have h2 : x * (5 * x ^ 5 + x ^ 2) = 5 * x ^ 6 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hPN : (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) ≤ x ^ depInProof_5 C A₁ a := by
    have := evalAeval_9.trans hPowEqPowPos_2; push_cast at this; exact this
  have hNInProof_9 : (1 : ℝ) ≤ N' := by exact_mod_cast hLeTransIdentity_28
  have hP0 : (0 : ℝ) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) := by positivity
  have hP : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ x ^ depInProof_5 C A₁ a := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) * N' :=
          le_mul_of_one_le_right hP0 hNInProof_9
      _ = (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) := by ring
      _ ≤ x ^ depInProof_5 C A₁ a := hPN
  exact EqEqNTheory.sMemEval h T (x ^ depInProof_5 C A₁ a) x N' N'' _ _ m eq' eq₂ _ _ (T ^ c) (Real.log 2) hPowEqLeTrans_31 hM1 hkeyImpl hh
    isPreconnectedInProof_12 (hNInProof_21.trans hPowEqPowPos_2) (Nat.cast_nonneg _) hNInProof_17 (Nat.cast_nonneg _) hP hP0 hPN (by positivity) hmxImpl
    (Nat.cast_nonneg _) heq (Nat.cast_nonneg _) hLogEqMulNonneg_10 (Nat.cast_nonneg _) hAlgebraMapNeZero hl1Impl hHahnSeriesIdentity hOneIdentity_12

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

