module

public import P.ResidueBoxFamilies.OrderReduction.ArtinLSeries2
public import P.ResidueBoxFamilies.OrderReduction.SqrtLePow
public import P.ResidueBoxFamilies.OrderReduction.LogBound2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition.MulSelfSqrtSqrtNonnegTheory

set_option maxHeartbeats 800000 in
theorem existsLogSqrt (C : ℝ) (mvPolynomialBound cN : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {T Θ h η ϖ J o ε realInProof_39 R D z ℓ Hn oneMemPow A sqrtInProof_30 : ℝ} {t : ℝ≥0} {k M m a : ℕ},
    100 ≤ Real.log T → Real.log T ≤ Θ → Θ ^ c ≤ T → T ^ c ≤ h → T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ h →
    16 * h ≤ k * (t : ℝ) → 3 ≤ k → (k : ℝ) ≤ T ^ (1 / 1000 : ℝ) →
    T ^ (-(1 / 2 : ℝ)) ≤ η → η ≤ Θ ^ (-(c : ℝ)) →
    4 ≤ J → J ≤ T → 0 ≤ ϖ → ϖ ^ 2 = 10 * Real.log J / J → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    0 ≤ o → o ≤ T ^ (-(1 / 2 : ℝ)) → 0 ≤ realInProof_39 → realInProof_39 ≤ T⁻¹ → 0 ≤ ε → ε ≤ 1 →
    1 ≤ M → (M : ℝ) * z ≤ T ^ (1 / 1000 : ℝ) → 1 ≤ z → z ≤ Θ → (m : ℝ) ≤ Θ →
    0 ≤ R → R / Real.sqrt M ≤ Θ → 1 ≤ ℓ → ℓ ≤ Θ → 1 ≤ Hn → Real.log (2 * Hn) ≤ Θ →
    0 ≤ oneMemPow → oneMemPow ≤ 1 → 1 / 2 ≤ A → A ≤ 1 → 0 ≤ sqrtInProof_30 → 1 ≤ a → a ≤ 2 →
    ∃ b R₀ : ℕ, 1 ≤ b ∧ b ∣ R₀ ∧
      (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) ≤ R₀ ∧
      (R₀ : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (M * z) * ℓ + 6) ∧
      R₀ / (t : ℝ) + o + 3 * realInProof_39 + 5 / t + 300 * Real.sqrt (M * z) * ℓ ≤ R + 600 * Real.sqrt (M * z) * ℓ ∧
      ∀ (sD endInProof η' S S' sqrtInProof_73 : ℝ),
        sD ≤ k * t * (D + sqrtInProof_73) →
        endInProof ≤ (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + oneMemPow) * Real.sqrt M)) - η') * η' +
          (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + oneMemPow) * Real.sqrt M)) - η') ^ 2 / (2 * k) →
        0 ≤ η' →
        k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow)) * Real.sqrt M) ≤ η' →
        3 / 4 * Real.sqrt S ≤ Real.sqrt S' → Real.sqrt S' ≤ Real.sqrt S → S ≤ m * M →
        k * t * (S - S') / 2 ≤ A * h * sqrtInProof_30 + 2 * h * η * M →
        (sD + Real.log a * endInProof +
                 12 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) *
                   (2 * ((t : ℝ) * (o + 3 * realInProof_39) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M +
                     Real.sqrt (artinLSeries_47 mvPolynomialBound Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T) / ⌊T ^ (1 / 100 : ℝ)⌋₊) + b) +
                 4 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) * artinLSeries_47 mvPolynomialBound Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T /
                   ((⌊T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * b) +
                 C * k * (2 * R₀ : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
                 C * k ^ 2 * (2 * R₀ : ℕ) * Real.log (2 * a * ⌈Hn⌉₊ * k * (2 * R₀ : ℕ))) / (k * t) ≤
          D + sqrtInProof_73 + A * h * sqrtInProof_30 * Real.log a +
            M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow) + t + Real.sqrt (k * (k * t) * h * ϖ) +
              (k * t + h) * T ^ (-(1 / 300 : ℝ))) := by
  obtain ⟨setoidSmul, hNCImpl⟩ : ∃ n : ℕ, |C| ≤ n := ⟨⌈|C|⌉₊, Nat.le_ceil _⟩
  refine ⟨3000 * (mvPolynomialBound + cN + setoidSmul + 20), fun c hc => ?_⟩
  intro T Θ h η ϖ J o ε realInProof_39 R D z ℓ Hn oneMemPow A sqrtInProof_30 t k M m a hLogBound_37 hΘ hPowLeT intermediateFieldInProof_131 tendstoFilter_6 intermediateFieldAdjoin_53 hhk hk3 hkT hOneBound_22 hLe_52
    extInProof_18 conjInProof_14 hValueNeZero_16 conjInProof_137 conjInProof_134 hONonneg_2 ho hValueNonneg hδ hε0 hSubMemPow hM1 cardInProof_128 hz1Impl submoduleFrame_36 hMBound_6 hR0Impl primeCondition_23 hLogEqLeTrans conjInProof_135 hOneLeHn submoduleFrame_37 hValueNonneg_107 hOneBound_65
    hA1 hA2 hValueNonneg_71 ha1Impl ha2Impl
  have hcKImpl : (mvPolynomialBound + cN + setoidSmul + 20) * 3000 ≤ c := (Nat.mul_comm _ _).trans_le hc
  have hc1 : mvPolynomialBound + cN + setoidSmul + 20 ≤ c := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) hcKImpl
  clear hc
  have hLe_50 : (100 : ℝ) ≤ Θ := le_trans hLogBound_37 hΘ
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hT0Impl : 0 < T := lt_of_lt_of_le (pow_pos hFrameIdentity_4 c) hPowLeT
  have hPowEqPowLePowRight_14 : ∀ j : ℕ, j ≤ c → Θ ^ j ≤ Θ ^ c := fun j hj => pow_le_pow_right₀ hOneStrictBound_2 hj
  have hbig : ∀ j : ℕ, j + 4 ≤ c → 10 ^ 8 * Θ ^ j ≤ Θ ^ c := by
    intro j hj
    have e1 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
        _ ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hLe_50 4
    calc (10 : ℝ) ^ 8 * Θ ^ j ≤ Θ ^ 4 * Θ ^ j := mul_le_mul_of_nonneg_right e1 (pow_nonneg hFrameIdentity_4.le _)
      _ = Θ ^ (j + 4) := by ring
      _ ≤ Θ ^ c := hPowEqPowLePowRight_14 _ hj
  set u := T ^ (1 / 3000 : ℝ) with starProjectionInProof
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0Impl _
  have hunImpl : ∀ n : ℕ, u ^ n = T ^ ((n : ℝ) / 3000) := by
    intro n
    rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    congr 1
    ring
  have hTuImpl : T = u ^ 3000 := by rw [hunImpl]; norm_num
  have hPowEqLeTrans_2 : T ^ (1 / 1000 : ℝ) = u ^ 3 := by rw [hunImpl]; norm_num
  have hmarkedImpl : T ^ (1 / 100 : ℝ) = u ^ 30 := by rw [hunImpl]; norm_num
  have hExpIdentity_11 : T ^ (-(1 / 300 : ℝ)) = (u ^ 10)⁻¹ := by rw [Real.rpow_neg hT0Impl.le, hunImpl]; norm_num
  have h2 : T ^ (-(1 / 2 : ℝ)) = (u ^ 1500)⁻¹ := by rw [Real.rpow_neg hT0Impl.le, hunImpl]; norm_num
  have hMulLeU : Θ ^ (mvPolynomialBound + cN + setoidSmul + 20) ≤ u := by
    have e1 : (Θ ^ (mvPolynomialBound + cN + setoidSmul + 20)) ^ 3000 ≤ u ^ 3000 := by
      calc (Θ ^ (mvPolynomialBound + cN + setoidSmul + 20)) ^ 3000 = Θ ^ ((mvPolynomialBound + cN + setoidSmul + 20) * 3000) := (pow_mul Θ _ 3000).symm
        _ ≤ Θ ^ c := hPowEqPowLePowRight_14 _ hcKImpl
        _ ≤ T := hPowLeT
        _ = u ^ 3000 := hTuImpl
    exact (pow_le_pow_iff_left₀ (pow_nonneg hFrameIdentity_4.le _) hu0.le (by norm_num)).1 e1
  clear hcKImpl
  have hLeTransIdentity_108 : Θ ≤ u := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) hMulLeU
  have hOneDivIdentity_2 : (100 : ℝ) ≤ u := le_trans hLe_50 hLeTransIdentity_108
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by rw [hTuImpl]; exact one_le_pow₀ hu1
  have hPowEqLeTrans_29 : (4 : ℝ) ≤ u ^ 30 := le_trans (by norm_num) (le_trans hOneDivIdentity_2 (le_self_pow₀ hu1 (by norm_num)))
  have ht0Impl : (0 : ℝ) < t := lt_of_lt_of_le (pow_pos hT0Impl c) tendstoFilter_6
  have hLeTransIdentity_174 : T ≤ (t : ℝ) := le_trans (by simpa using pow_le_pow_right₀ coefficientNormInProof (by omega : 1 ≤ c)) tendstoFilter_6
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hku : (k : ℝ) ≤ u ^ 3 := by rw [← hPowEqLeTrans_2]; exact hkT
  have realInProof_76 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have boundedDegree_139 : (M : ℝ) ≤ u ^ 3 := by
    rw [← hPowEqLeTrans_2]; exact le_trans (le_mul_of_one_le_right (by positivity) hz1Impl) cardInProof_128
  have hPowEqPowLePowRight_166 : u ^ 3 ≤ T := by rw [hTuImpl]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have zeroLeCardDistinct : (k : ℝ) ≤ t := le_trans (le_trans hku hPowEqPowLePowRight_166) hLeTransIdentity_174
  have listHeightLog : 0 ≤ h := le_trans ht0Impl.le intermediateFieldAdjoin_53
  set s := Real.sqrt (t : ℝ) with hs_defImpl
  have htsImpl : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  have hs : u ^ 3000 ≤ s := by
    rw [hs_defImpl, ← hTuImpl]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT0Impl.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) tendstoFilter_6)
  set mvPolynomialIff := ⌊T ^ (1 / 100 : ℝ)⌋₊ with hkp
  have hPowEqOneLePow_64 : (mvPolynomialIff : ℝ) ≤ u ^ 30 := by rw [hkp, hmarkedImpl]; exact Nat.floor_le (by positivity)
  have hPowEqLtOfLeOfLt_2 : u ^ 30 / 4 ≤ (mvPolynomialIff : ℝ) := by
    have e := Nat.lt_floor_add_one (u ^ 30)
    rw [hkp, hmarkedImpl]
    linarith
  have hSmulCommIdentity : (0 : ℝ) < mvPolynomialIff := lt_of_lt_of_le (by positivity) hPowEqLtOfLeOfLt_2
  have hSqrt_20 : (1 : ℝ) ≤ mvPolynomialIff := by linarith
  have hq1Impl : (1 : ℝ) ≤ Θ ^ mvPolynomialBound := one_le_pow₀ hOneStrictBound_2
  have hLogBound_46 : Θ ^ mvPolynomialBound ≤ u := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hMulLeU
  have hMulLeOne_9 : Θ ^ mvPolynomialBound * k * ϖ ≤ 1 := by
    calc Θ ^ mvPolynomialBound * k * ϖ ≤ Θ ^ c * k * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPowEqPowLePowRight_14 _ (by omega)) (Nat.cast_nonneg _)) hValueNeZero_16
      _ = k * Θ ^ c * ϖ := by ring
      _ ≤ 1 := conjInProof_134
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [hs_defImpl, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  set err := artinLSeries_47 mvPolynomialBound Θ M mvPolynomialIff h ϖ t T with errArtinLSeries
  have hErrBound : err = Θ ^ mvPolynomialBound * M * (mvPolynomialIff * h * t * ϖ + h ^ 2 + M * mvPolynomialIff ^ 2 * s ^ 3 + mvPolynomialIff ^ 2 * t ^ 2 / T) := by
    rw [errArtinLSeries, artinLSeries_47, h32]
  have hUnfoldIdentity_2 : 0 ≤ err := by
    rw [hErrBound]
    apply mul_nonneg (mul_nonneg (pow_nonneg hFrameIdentity_4.le _) (Nat.cast_nonneg _))
    have a1 : 0 ≤ (mvPolynomialIff : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg mvPolynomialIff) listHeightLog) ht0Impl.le) hValueNeZero_16
    have a3 : 0 ≤ (M : ℝ) * mvPolynomialIff ^ 2 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have a4Impl : 0 ≤ (mvPolynomialIff : ℝ) ^ 2 * t ^ 2 / T := div_nonneg (by positivity) hT0Impl.le
    have a2 := sq_nonneg h
    linarith
  set w := Real.sqrt (err / mvPolynomialIff) with algebraMapInProof_188
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨hW1Impl, hW2Impl⟩ := sqrtBound_38 (q := Θ ^ mvPolynomialBound) (u := u) (M := (M : ℝ)) (k := (k : ℝ)) (k' := (mvPolynomialIff : ℝ))
    (T := T) (h := h) (ϖ := ϖ) (t := (t : ℝ)) (s := s) (pow_nonneg hFrameIdentity_4.le _) hLogBound_46 hMulLeOne_9 hValueNeZero_16 hOneDivIdentity_2 realInProof_76 boundedDegree_139
    hk1Impl hku hPowEqLtOfLeOfLt_2 hPowEqOneLePow_64 hTuImpl listHeightLog hhk htsImpl hs
  rw [← hErrBound, ← algebraMapInProof_188] at hW1Impl hW2Impl
  set b : ℕ := max 1 ⌈w⌉₊ with hcposInProof_3
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0Impl : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have complexInProof_10 : (b : ℝ) ≠ 0 := hb0Impl.ne'
  have finiteIndexInProof_16 : (b : ℝ) ≤ w + 1 := by
    rw [hcposInProof_3, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hw0).le
  have hbw : w ≤ b := by
    have e : (⌈w⌉₊ : ℝ) ≤ b := by exact_mod_cast (le_max_right 1 ⌈w⌉₊ : ⌈w⌉₊ ≤ b)
    exact le_trans (Nat.le_ceil w) e
  have hSqrtEqSqrtNonneg_2 := Real.sqrt_nonneg (M : ℝ)
  have hSqrtIdentity_33 : Real.sqrt M ≤ Real.sqrt (M * z) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) hz1Impl)
  have hCardEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ Real.sqrt (M * z) := by
    have e := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le realInProof_76 hz1Impl)
    rwa [Real.sqrt_one] at e
  have hSqrtEqOneLeMulOfOneLeOfOneLe_2 : (1 : ℝ) ≤ Real.sqrt (M * z) * ℓ := one_le_mul_of_one_le_of_one_le hCardEqOneLeMulOfOneLeOfOneLe_3 hLogEqLeTrans
  have hSqrtEqBy_22 : Real.sqrt M ≤ 100 * Real.sqrt (M * z) * ℓ := by
    have := mul_le_mul_of_nonneg_left hLogEqLeTrans (Real.sqrt_nonneg ((M : ℝ) * z))
    linarith
  have ht1Impl : (1 : ℝ) ≤ t := le_trans coefficientNormInProof hLeTransIdentity_174
  have hbt : (b : ℝ) ≤ t * (100 * Real.sqrt (M * z) * ℓ + 1) := by
    have e := mul_le_mul_of_nonneg_left hSqrtEqBy_22 ht0Impl.le
    linarith
  set F := (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) with spaceCircleMap
  have hF0 : 0 ≤ F := by
    have := Real.sqrt_nonneg ((M : ℝ) * z)
    have : 0 ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 := by linarith only [hR0Impl, hSqrtEqOneLeMulOfOneLeOfOneLe_2]
    exact mul_nonneg ht0Impl.le this
  set R₀ : ℕ := b * ⌈F / b⌉₊ with sqrtInProof_44
  have hCastMulIdentity : (R₀ : ℝ) = b * ⌈F / b⌉₊ := by rw [sqrtInProof_44, Nat.cast_mul]
  have hSubMemIdeal : F ≤ R₀ := by
    rw [hCastMulIdentity]
    calc F = b * (F / b) := by field_simp
      _ ≤ b * ⌈F / b⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hb0Impl.le
  have injectiveAlgebraMap_26 : (R₀ : ℝ) ≤ F + b := by
    rw [hCastMulIdentity]
    have e := Nat.ceil_lt_add_one (div_nonneg hF0 hb0Impl.le)
    calc (b : ℝ) * ⌈F / b⌉₊ ≤ b * (F / b + 1) := mul_le_mul_of_nonneg_left e.le hb0Impl.le
      _ = F + b := by field_simp
  have hSqrtEqBy_49 : (R₀ : ℝ) ≤ t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
    have : F + t * (100 * Real.sqrt (M * z) * ℓ + 1) = t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
      rw [spaceCircleMap]; ring
    linarith
  refine ⟨b, R₀, hb1, ⟨_, rfl⟩, hSubMemIdeal, hSqrtEqBy_49, ?_, ?_⟩
  · have hValuationEqBy : (R₀ : ℝ) / t ≤ R + 200 * Real.sqrt (M * z) * ℓ + 6 := by
      rw [div_le_iff₀ ht0Impl]; linarith
    have hPrimrecSuccIdentity : o ≤ 1 := by
      have : T ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [h2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      linarith
    have hδ1 : realInProof_39 ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ coefficientNormInProof)
    have hByIdentity_382 : 5 / (t : ℝ) ≤ 1 := by
      rw [div_le_one ht0Impl]
      have : (100 : ℝ) ≤ T := le_trans hOneDivIdentity_2 (by rw [hTuImpl]; exact le_self_pow₀ hu1 (by norm_num))
      linarith
    linarith
  · intro sD endInProof η' S S' sqrtInProof_73 boundedDegree_140 hbasisInr existsCongr hlowImpl ltTransPolynomialIdentityLt hle hValuationIdentity_2 transvectionInProof_6
    have hLamEqLtOfLtOfLe : (0 : ℝ) < k * t := mul_pos (by linarith) ht0Impl
    rw [div_le_iff₀ hLamEqLtOfLtOfLe]
    have hSqrt_3 : 1 ≤ k := by omega
    have hOneStrictBound_5 : ϖ ≤ 1 := by
      have e1 : (1 : ℝ) ≤ k * Θ ^ c := one_le_mul_of_one_le_of_one_le hk1Impl (one_le_pow₀ hOneStrictBound_2)
      have e2 := mul_le_mul_of_nonneg_right e1 hValueNeZero_16
      linarith
    have hValuePos_37 : 0 < η := lt_of_lt_of_le (by rw [h2]; exact inv_pos.2 (pow_pos hu0 _)) hOneBound_22
    have hLeTransIdentity_95 : η ≤ 1 := le_trans hLe_52 (Real.rpow_le_one_of_one_le_of_nonpos hOneStrictBound_2 (by simp))
    have hOneBound_43 : (1 : ℝ) ≤ a := by exact_mod_cast ha1Impl
    have hIdealEqHa_2 : (a : ℝ) ≤ 2 := by exact_mod_cast ha2Impl
    have hLogBoundIdentity_11 := logBound_255 (c := c) (a := (a : ℝ)) hSqrt_3 ht0Impl listHeightLog hhk hValueNeZero_16 hOneStrictBound_5 hε0 hSubMemPow hValueNonneg_107 hOneBound_65 hValuePos_37 hLeTransIdentity_95 hOneStrictBound_2
      (hbig (cN + 1) (by omega)) realInProof_76 hMBound_6 hA1 hValueNonneg_71 hOneBound_43 hIdealEqHa_2 existsCongr hlowImpl hbasisInr ltTransPolynomialIdentityLt hle hValuationIdentity_2 transvectionInProof_6
    have hHc : (⌈Hn⌉₊ : ℝ) < Hn + 1 := Nat.ceil_lt_add_one (by linarith)
    have hValuationIdentity_29 : Hn ≤ (⌈Hn⌉₊ : ℝ) := Nat.le_ceil Hn
    have hAbsPosIdentity : (0 : ℝ) < 2 * ⌈Hn⌉₊ := by linarith
    have hL0Impl : 0 ≤ Real.log (2 * ⌈Hn⌉₊) := Real.log_nonneg (by linarith)
    have hLogIdentity_3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hL : Real.log (2 * ⌈Hn⌉₊) ≤ 2 * Θ := by
      have e1 : Real.log (2 * ⌈Hn⌉₊) ≤ Real.log (2 * (2 * Hn)) := Real.log_le_log hAbsPosIdentity (by linarith)
      rw [Real.log_mul (x := 2) (y := 2 * Hn) (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hSqrtIdentity_10 : Real.sqrt (M : ℝ) ≤ M := sqrtLeX realInProof_76
    have hRBound_2 : R ≤ Θ * Real.sqrt M := by
      have hOneLeSM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by linarith)
      have := (div_le_iff₀ hOneLeSM).1 primeCondition_23
      linarith
    have heightLeFinrank : Real.sqrt z ≤ Θ := le_trans (sqrtLeX hz1Impl) submoduleFrame_36
    have hSqrtEqBy_50 : Real.sqrt (M * z) * ℓ ≤ Θ ^ 2 * Real.sqrt M := by
      rw [Real.sqrt_mul hM0Impl]
      have := mul_le_mul (mul_le_mul_of_nonneg_left heightLeFinrank hSqrtEqSqrtNonneg_2) conjInProof_135 (by linarith) (mul_nonneg hSqrtEqSqrtNonneg_2 hFrameIdentity_4.le)
      have e : Real.sqrt (M : ℝ) * Θ * Θ = Θ ^ 2 * Real.sqrt M := by ring
      linarith
    have hρ : (R₀ : ℝ) ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by
      have hSqrtEqBy_11 : (1 : ℝ) ≤ Real.sqrt M := by
        have e := Real.sqrt_le_sqrt realInProof_76
        rwa [Real.sqrt_one] at e
      have hTBound_3 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ hOneStrictBound_2
      have i0 : Θ * Real.sqrt M ≤ Θ ^ 2 * Real.sqrt M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hOneStrictBound_2 (by norm_num)) hSqrtEqSqrtNonneg_2
      have i1Impl : (1 : ℝ) ≤ Θ ^ 2 * Real.sqrt M := one_le_mul_of_one_le_of_one_le hTBound_3 hSqrtEqBy_11
      have i2Impl : R + 200 * Real.sqrt (M * z) * ℓ + 6 ≤ 207 * Θ ^ 2 * Real.sqrt M := by linarith
      have := mul_le_mul_of_nonneg_left i2Impl ht0Impl.le
      linarith
    have hτ : (R₀ : ℝ) * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by
      have i1Impl := mul_le_mul hρ hL hL0Impl (by positivity)
      have i2Impl := mul_le_mul_of_nonneg_left i1Impl (sq_nonneg (k : ℝ))
      have e : (k : ℝ) ^ 2 * (207 * Θ ^ 2 * Real.sqrt M * t * (2 * Θ)) =
          414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by ring
      linarith
    have hY0Impl : 0 ≤ (t : ℝ) * (o + 3 * realInProof_39) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M := by
      have := mul_nonneg ht0Impl.le (by linarith : 0 ≤ o + 3 * realInProof_39)
      have memComplSingletonIff : 0 ≤ 20 / T := div_nonneg (by norm_num) hT0Impl.le
      have := mul_nonneg (mul_nonneg ht0Impl.le (by linarith : 0 ≤ ε + 9 * ϖ + 20 / T)) hSqrtEqSqrtNonneg_2
      linarith
    have he₁ : Real.sqrt err / mvPolynomialIff ≤ w := by
      rw [algebraMapInProof_188, Real.sqrt_div hUnfoldIdentity_2]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hSmulCommIdentity) (sqrtLeX hSqrt_20)
    have he₂ : err / (mvPolynomialIff * b) ≤ w := by
      have e1 : err / (mvPolynomialIff * b) = w ^ 2 / b := by
        rw [algebraMapInProof_188, Real.sq_sqrt (div_nonneg hUnfoldIdentity_2 hSmulCommIdentity.le), div_div]
      rw [e1, div_le_iff₀ hb0Impl]
      have := mul_le_mul_of_nonneg_left hbw hw0
      linarith
    have hV0 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := by rw [hExpIdentity_11]; exact inv_nonneg.2 (pow_nonneg hu0.le _)
    have hvle : ∀ n : ℕ, 10 ≤ n → (u ^ n)⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := fun n hn => by
      rw [hExpIdentity_11]; exact inv_anti₀ (pow_pos hu0 10) (pow_le_pow_right₀ hu1 hn)
    have hov : o + 3 * realInProof_39 ≤ 4 * T ^ (-(1 / 300 : ℝ)) := by
      have i1Impl : o ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h2]; exact ho) (hvle 1500 (by norm_num))
      have i2Impl : realInProof_39 ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← hTuImpl]; exact hδ) (hvle 3000 (by norm_num))
      linarith
    have hTvImpl : 20 / T ≤ 20 * T ^ (-(1 / 300 : ℝ)) := by
      have e : T⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := by
        calc T⁻¹ = (u ^ 3000)⁻¹ := by rw [← hTuImpl]
          _ ≤ _ := hvle 3000 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left e (by norm_num)
    have hSqrtIdentity_14 : ϖ ≤ Real.sqrt ϖ := xLeSqrt_2 hValueNeZero_16 hOneStrictBound_5
    have hLe_72 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hValuePos_37.le _
    have hso := Real.sqrt_nonneg oneMemPow
    have hE0 : 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow := by
      have := Real.sqrt_nonneg ϖ
      linarith
    have hAddLeMul : ε + 9 * ϖ ≤ 9 * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow) := by linarith
    have hSqrtIdentity_28 : Real.sqrt (k * (k * t) * h * ϖ) = k * Real.sqrt (t * h * ϖ) := by
      rw [show (k : ℝ) * (k * t) * h * ϖ = k ^ 2 * (t * h * ϖ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _)]
    have hPowIdentity_467 : ((k : ℝ) * t + h) / u ^ 10 = (k * t + h) * T ^ (-(1 / 300 : ℝ)) := by
      rw [hExpIdentity_11, div_eq_mul_inv]
    have hSqrtBound_8 : (k : ℝ) * Real.sqrt M * w ≤ Real.sqrt (Θ ^ mvPolynomialBound) * M *
        (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * T ^ (-(1 / 300 : ℝ)))) := by
      rw [hSqrtIdentity_28, ← hPowIdentity_467]
      exact hW2Impl
    have hQ1Impl := sqrtBound_35 hSqrt_3 ht0Impl listHeightLog realInProof_76 hOneStrictBound_2 zeroLeCardDistinct hw0 hV0 hONonneg_2 hValueNonneg hov hTvImpl hAddLeMul hE0 hSqrtBound_8
    have hValueNonneg_147 : 0 ≤ ((k : ℝ) * t + h) * T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0Impl.le) listHeightLog) hV0
    have fieldRangeInProof_4 := sqrtLePow_8 (c := c) hSqrt_3 ht0Impl hFrameIdentity_4 hM0Impl (Nat.cast_nonneg R₀) hL0Impl hY0Impl hw0 he₁ he₂ finiteIndexInProof_16 hτ hQ1Impl hE0
      (Real.sqrt_nonneg _) hValueNonneg_147 (hbig (mvPolynomialBound + 3) (by omega))
    have hCLeSetoidSmul : C ≤ Θ ^ setoidSmul := by
      have e1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) setoidSmul
      rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at e1
      have e2 : (0 : ℝ) ≤ setoidSmul := Nat.cast_nonneg setoidSmul
      have e3Impl := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Θ - 1 by linarith) e2
      linarith [le_abs_self C]
    have hF1Impl : (1 : ℝ) ≤ F := by
      rw [spaceCircleMap]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 by linarith) ht0Impl.le
      linarith
    have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hu1) hs
    have mulIdentity_8 : (k : ℝ) ≤ s := le_trans (le_trans hku (pow_le_pow_right₀ hu1 (by norm_num))) hs
    have sqrtInProof_22 : (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t := by
      have a1 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hFrameIdentity_4.le hLeTransIdentity_108 2
      have a2 : Real.sqrt M ≤ u ^ 3 := le_trans hSqrtIdentity_10 boundedDegree_139
      have a3 : (414 : ℝ) ≤ u ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hOneDivIdentity_2 2)
      have a4Impl : u ^ 10 ≤ T := by rw [hTuImpl]; exact pow_le_pow_right₀ hu1 (by norm_num)
      have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
      have hu3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu0.le 3
      calc (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) = 414 * (k * Θ ^ 2 * Real.sqrt M) := by ring
        _ ≤ u ^ 2 * (u ^ 3 * u ^ 2 * u ^ 3) :=
          mul_le_mul a3 (mul_le_mul (mul_le_mul hku a1 (sq_nonneg _) hu3) a2 hSqrtEqSqrtNonneg_2
            (mul_nonneg hu3 hu2)) (by positivity) hu2
        _ = u ^ 10 := by ring
        _ ≤ T := a4Impl
        _ ≤ t := hLeTransIdentity_174
    obtain ⟨hL3, frameInProof_5⟩ := logBound_445 (c := c) (C := C) (a := (a : ℝ)) (H := (⌈Hn⌉₊ : ℝ)) hSqrt_3 ht0Impl htsImpl hs1 mulIdentity_8
      hLe_50 realInProof_76 hCLeSetoidSmul (hbig (setoidSmul + 3) (by omega)) (hbig (setoidSmul + 5) (by omega)) (le_trans hku hPowEqPowLePowRight_166) hΘ hρ
      (le_trans hF1Impl hSubMemIdeal) hOneBound_43 hIdealEqHa_2 (by linarith) hL sqrtInProof_22
    have hAddNeZero_3 : ((2 * R₀ : ℕ) : ℝ) = 2 * R₀ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [hAddNeZero_3]
    have hLogSqrt : (D + sqrtInProof_73 + A * h * sqrtInProof_30 * Real.log a + M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ +
        η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow) + t + Real.sqrt (k * (k * t) * h * ϖ) +
        (k * t + h) * T ^ (-(1 / 300 : ℝ)))) * (k * t) =
        k * t * (D + sqrtInProof_73) + k * t * (A * h * sqrtInProof_30 * Real.log a) +
          k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow))) / 2 +
          k * t * (Θ ^ c * (M * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt oneMemPow) / 2 + t / 2 +
            Real.sqrt (k * (k * t) * h * ϖ) + (k * t + h) * T ^ (-(1 / 300 : ℝ))))) +
          k * t * (M * Θ ^ c * t) / 4 + k * t * (M * Θ ^ c * t) / 4 := by ring
    rw [hLogSqrt]
    linarith only [boundedDegree_140, hLogBoundIdentity_11, fieldRangeInProof_4, hL3, frameInProof_5]

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
