module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.FamGtMatrix
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.GaloisPrimeEstimates.PrimeDigitElements.MulLePow


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.ProjectiveLineCones

open Classical

private theorem coeffCondition_97 {w : PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {R R' o o' e : ℝ}
    (h : CoeffCondition_3 y R o) (hn : CondSuccCondition y' y e) (he : e ≤ 0) (hR : R ≤ R') (ho : o ≤ o') : CoeffCondition_3 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu
    refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt hR ha)⟩
    rw [← h1]
    exact u.anti (by linarith)
  · have h3 := hn X hX
    linarith [dist_triangle u (y.Y X) (y'.Y X), dist_comm (y.Y X) (y'.Y X)]

private theorem nLePow_3 {y T : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hT : y ^ k ≤ T) :
    y ≤ T ^ ((1 : ℝ) / k) := by
  calc y = (y ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hk).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hy k) hT (by positivity)
    _ = T ^ ((1 : ℝ) / k) := by rw [one_div]

theorem logLePow_75 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AtTopMeasureCondition sc Q₁ ((MatrixInProof.matrixInProof_42 (g a)).of_applyInProof h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : SpecAlgebraicClosureCarrier, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (famBox_5 r (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl))))
        (((Fintype.card σ₀ * R' : ℕ) : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨2000 + 243 * (⌈|A|⌉₊ + 2), fun c hc => ?_⟩⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hs hst hr1 hrm hmn hDepPos_3 hValueNonneg_21 hOneBound_22 hqqImpl logInProof_150 hq'
    sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl hscImpl S Q₀ Q₁ _ _ hAevalGtElim hQ1Impl hSymbol_4 hLogBound_41 hLogEqFilter differentiableOnEqExp J R'
    hPowEqLeCeil hHRIdentity v hvImpl
  haveI := hNeInProof
  have hc1 : 2000 ≤ c := le_trans (Nat.le_add_right 2000 _) hc
  have hc2Impl : (⌈|A|⌉₊ + 2) * 243 ≤ c := by
    rw [mul_comm]
    exact le_trans (Nat.le_add_left _ _) hc
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) hc1)
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hst.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hPowEqPowLePowRight_14 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hst.pow_le
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T := by
      rw [← pow_mul, show 2 * 1000 = 2000 by norm_num]
      exact hPowEqPowLePowRight_14 2000 hc1
    have h2 := nLePow_3 (k := 1000) (by norm_num) (pow_nonneg hFrameIdentity_4 2) h1
    rwa [show ((1000 : ℕ) : ℝ) = 1000 by norm_num] at h2
  have hMulEqMulLeMulOfNonnegRight_2 : Θ + 4 ≤ Θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hLe_50 hFrameIdentity_4
    rw [sq]
    linarith
  have hσ1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos
  have hMr : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h2 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    exact le_mul_of_one_le_left h2 h1
  have hMBound_10 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hst.names
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> norm_num [padicIntDistinct]
  have hρ : ((padicIntDistinct v : ℝ≥0) : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    push_cast
    linarith
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    rintro u rfl
    rcases hvImpl with h | h | h
    · cases h
      norm_num
    · cases h
      norm_num
    · cases h
  have hY : (1 : ℝ) ≤ sc.Y := by
    have := (ZeroFreeHalfPlane.PowLePowRightLeSelfPowTheory.notNonemptyIffEqEmptySumEmptyLe sc).2
    linarith
  have hY0Impl : (0 : ℝ) ≤ sc.Y := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := by
    have h1 : sc.T ^ c ≤ h := hs.hPowLeH
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
    linarith
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hhT : h ≤ (h * sc.T) ^ c := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right listHeightLog.le coefficientNormInProof
    have h2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
    exact h1.trans (le_self_pow₀ h2 hc0)
  have hAevalAevalDistinct : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ := by
    have hτ : sc.T * h⁻¹ ≤ sc.τ := hs.hMulBound_3
    have hExpBound_10 : (10 : ℝ) ≤ sc.T ^ 10 := by
      have := le_self_pow₀ coefficientNormInProof (by norm_num : (10 : ℕ) ≠ 0)
      linarith
    have hSqrtBound_2 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hY (Nat.le_mul_of_pos_left _ (by norm_num))
    have hLamIdentity_3 : (0 : ℝ) ≤ sc.Y ^ (3 * sc.n) := pow_nonneg hY0Impl _
    have hPowEqLeTrans_112 : sc.Y ^ (3 * sc.n) * h ≤ q' := le_trans (mul_le_mul_of_nonneg_left hhT hLamIdentity_3) hq'
    have multinomialInProof_2 : sc.Y ^ (3 * sc.n) * h * sc.T ^ 10 ≤ Q₀ :=
      le_trans (mul_le_mul_of_nonneg_right hPowEqLeTrans_112 (pow_nonneg hT0Impl.le 10)) hAevalGtElim
    have h1 : 10 * sc.Y ^ sc.n ≤ sc.T ^ 10 * sc.Y ^ (3 * sc.n) :=
      mul_le_mul hExpBound_10 hSqrtBound_2 (pow_nonneg hY0Impl _) (pow_nonneg hT0Impl.le 10)
    have inlInProof_57 : 0 ≤ sc.T * h⁻¹ := mul_nonneg hT0Impl.le (inv_nonneg.mpr listHeightLog.le)
    calc 10 * sc.Y ^ sc.n * sc.T ≤ (sc.T ^ 10 * sc.Y ^ (3 * sc.n)) * sc.T := mul_le_mul_of_nonneg_right h1 hT0Impl.le
      _ = sc.T * (sc.Y ^ (3 * sc.n) * sc.T ^ 10) := by ring
      _ = (sc.T * h⁻¹) * (sc.Y ^ (3 * sc.n) * h * sc.T ^ 10) := by
        field_simp
      _ ≤ sc.τ * Q₀ := mul_le_mul hτ multinomialInProof_2 (by positivity) (by linarith [sc.valuePos_2])
  have hE := ShiftedCoefficientFamilies.coeffConditionFam (Q := fun _ : σ₀ × Fin (r + 1) => Q₁)
    (Q' := fun _ : σ₀ × Fin (r + 1) => Q₀) hscImpl v hv' 0 (padicIntDistinct v) hρ (fun α => J α.1) (fun _ => hAevalAevalDistinct)
    (fun _ => differentiableOnEqExp) hnm
  have hN := (ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
    (ToEmbeddingMeanTheory.famGtMatrix_2 w r J)).smul (padicIntDistinct v)
  refine coeffCondition_97 hE hN (by simp) ?_ ?_
  ·
    have hMulIdentity_502 : 0 < 2 / 5 * h := by linarith
    rw [Real.coe_toNNReal _ hMulIdentity_502.le, le_div_iff₀ hMulIdentity_502]
    push_cast
    have hσ : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have hMapInjectiveDistinct : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
    have h1 := le_mul_of_one_le_left hMapInjectiveDistinct hσ
    have h2 : sc.G ^ 2 * (2 / 5 * h) = 2 / 5 * h * sc.G ^ 2 := mul_comm _ _
    linarith
  ·
    have hPowEqBy_482 : (Θ ^ (⌈|A|⌉₊ + 2)) ^ 243 ≤ sc.T := by
      rw [← pow_mul]
      exact hPowEqPowLePowRight_14 _ hc2Impl
    have hPowNonnegIdentity := nLePow_3 (k := 243) (by norm_num) (pow_nonneg hFrameIdentity_4 _) hPowEqBy_482
    have hErrBound : ResidueFamilyEstimates.oneInProof sc 5 = (sc.T ^ ((1 : ℝ) / ((243 : ℕ) : ℝ)))⁻¹ := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [Real.rpow_neg hT0Impl.le]
      norm_num
    have hZModEqBy_4 : 0 < Θ ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hA : Θ ^ A * 200 ≤ Θ ^ (⌈|A|⌉₊ + 2) := by
      have h1 : Θ ^ A ≤ Θ ^ (⌈|A|⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 ((le_abs_self A).trans (Nat.le_ceil _))
      have h2 : (200 : ℝ) ≤ Θ ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right hLe_50 hFrameIdentity_4
        rw [sq]
        linarith
      rw [pow_add]
      exact mul_le_mul h1 h2 (by norm_num) (pow_nonneg hFrameIdentity_4 _)
    have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have hk0Impl : 0 < Θ ^ (⌈|A|⌉₊ + 2) := pow_pos (by linarith) _
    rw [hErrBound, Real.rpow_neg hFrameIdentity_4]
    have hfin : (Θ ^ A * 200)⁻¹ ≤ (Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200 := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr hZModEqBy_4.le) hM1) (by norm_num)
    exact ((inv_anti₀ hk0Impl hPowNonnegIdentity).trans (inv_anti₀ (mul_pos hZModEqBy_4 (by norm_num)) hA)).trans hfin

end ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory
