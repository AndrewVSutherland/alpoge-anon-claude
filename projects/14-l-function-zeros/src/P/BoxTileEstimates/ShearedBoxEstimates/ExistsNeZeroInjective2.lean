module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.LogBound2
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZeroInjective
public import P.RationalPointApproximation.FamilyOperations.DistLeAdd3
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroInjective
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeCoeffCondition
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.BoxTileEstimates.ShearedBoxEstimates.PowBound
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure
public import P.BoxTileEstimates.ShearedBoxEstimates.PowBound3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

namespace SubNonposSqrtOneTheory

theorem oneLePow_38 {M P m Θ T F ε y2 s2 : ℝ} (hM0Impl : 0 ≤ M) (hP : P ≤ M) (hm0 : 0 ≤ m)
    (hT : 2 ≤ T) (hLogLePow_14 : M ≤ T) (hSubMemPow : ε ≤ 1) (hF0 : 0 ≤ F) (hsq : s2 ≤ M * m)
    (hy2 : y2 ≤ s2 + P * m + ε) (hPowLeMul_7 : F ^ 2 ≤ M * Θ) (onePointZMod_41 : F ^ 2 ≤ M * (T / 100))
    (hcaseImpl : M = 0 ∨ (1 ≤ M ∧ m * 0.69 + 1 ≤ Θ ∧ m * 0.69 + 1 ≤ T / 100)) :
    1 ≤ M ^ 2 * Θ + 1 ∧ M * F ≤ M ^ 2 * Θ + 1 ∧ F + 1 ≤ 2 * (M ^ 2 * Θ + 1) ∧ F ≤ T ∧
      y2 ≤ 4 * (M ^ 2 * Θ + 1) ∧ y2 ≤ T ^ 2 := by
  have hT0Impl : 0 ≤ T := by linarith
  have hcoordEach_2 : 4 ≤ T ^ 2 := by nlinarith
  have hSubringGtMvPolynomial : P * m ≤ M * m := mul_le_mul_of_nonneg_right hP hm0
  have hMulEqMulNonneg_55 : 0 ≤ M * m := mul_nonneg hM0Impl hm0
  rcases hcaseImpl with hM | ⟨hM1, hHcase, hTm⟩
  · subst hM
    have hMap_2 : F ^ 2 ≤ 0 := by simpa using hPowLeMul_7
    have hFMemDep : F = 0 := by nlinarith [sq_nonneg F]
    subst hFMemDep
    refine ⟨by simp, by simp, by norm_num, hT0Impl, ?_, ?_⟩
    · simp at hsq hSubringGtMvPolynomial; linarith
    · simp at hsq hSubringGtMvPolynomial; linarith
  · have hOneStrictBound_2 : 1 ≤ Θ := by linarith [mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 0.69)]
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    have hMulEqOneLeMulOfOneLeOfOneLe_15 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM1 hOneStrictBound_2
    have hMulEqOne_2 : M ≤ M * M := le_mul_of_one_le_left hM0Impl hM1
    have hPowEqMulLeMulOfNonnegLeft_12 : M * Θ ≤ M ^  2 * Θ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right hMulEqOne_2 hFrameIdentity_4
    have hMulIdentity_504 : 0 ≤ M * Θ := by linarith
    have hIntermediateFieldIdentity_3 : F ≤ M * Θ := by
      have h2 : F ^ 2 ≤ (M *    Θ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hF0 hMulIdentity_504 two_ne_zero).1 h2
    have hOnePointZMod : F ≤ T := by
      have h2 : F ^ 2 ≤ T ^     2 := by
        have := mul_le_mul_of_nonneg_right hLogLePow_14 (by linarith : (0 : ℝ) ≤ T / 100)
        nlinarith
      exact (pow_le_pow_iff_left₀ hF0 hT0Impl two_ne_zero).1 h2
    have conjInProof_2 : M * F ≤ M ^ 2 * Θ := by
      calc M * F ≤ M * (M *     Θ) := mul_le_mul_of_nonneg_left hIntermediateFieldIdentity_3 hM0Impl
        _ = M ^ 2 * Θ := by     ring
    have monicInProof_38 : M * (m * 0.69) ≤ M * Θ := mul_le_mul_of_nonneg_left (by linarith) hM0Impl
    have hMulEqMulLeMulOfNonnegRight_22 : M * m ≤ T *  m := mul_le_mul_of_nonneg_right hLogLePow_14 hm0
    have hMulEqMulLeMulOfNonnegLeft_22 : T * (m * 0.69) ≤ T * (T / 100) := mul_le_mul_of_nonneg_left (by linarith) hT0Impl
    refine ⟨by linarith, by     linarith, by linarith, hOnePointZMod, ?_, ?_⟩
    · nlinarith
    · nlinarith

end SubNonposSqrtOneTheory

private theorem coefficientNormLeTrans_2 {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hT : (100 : ℝ) ≤ sc.T)
    (logInProof_149 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl rInProof_4 σ : Type} [Fintype σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : PrimePrimeLogPosTilesData c' sc g e st m l L q₀ N Q H) :
    PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have isPreconnectedInProof_12 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  have hCStrictBound : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ logInProof_149 hcc
  refine { h with posCardLe := fun α => ?_, hLe_4 := fun α => ?_, hPowBound_17 := fun α => ?_, tilesInProof := fun π => ?_ }
  · have h1 := h.posCardLe α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.hLe_4 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.hPowBound_17 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.tilesInProof π
    have hH : 0 ≤ H := le_trans zero_le_one h.oneBound_4
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

set_option maxHeartbeats 800000 in
theorem existsNeZeroInjective_5 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ Z : MixedSampleSpace → Box N, IsUniformLocal Z →
      radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y Z) ^ 2 ≤
        rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
          c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) + (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cBImpl, hB⟩ := BoxMeasureTheoryTheory.logBound_67 hS (2 * c₁ + 60)
  obtain ⟨cS, hValuationIdentity_2⟩ := existsNeZeroInjective_2 hS (2 * c₁ + 60)
  obtain ⟨cN, hN⟩ := RevMeasureTheoryTheory.existsNeZeroInjective_4 hS (2 * c₁ + 60)
  obtain ⟨matrixInProof_11, hR⟩ := RevMeasureTheoryTheory.powLeCoeffCondition hS (2 * c₁ + 60)
  refine ⟨cBImpl + cS + cN + matrixInProof_11 + 4000000 * (cN + 1) + 2 * cN + 160000 + 4000000, ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hLoLeHi_2 J k ν hν hk hkT
    realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 Θ hΘ Z hZImpl
  obtain ⟨B', hIndepIdentity_4⟩ := RevMeasureTheoryTheory.locEqMeasure Q Z hZImpl
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.oneLtHaveIMem
  have ht1Impl : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ1
  have ht0Impl : (0 : ℝ≥0) < σ' := lt_of_lt_of_le one_pos hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := le_trans ht1Impl realInProof_65
  have hε0 : 0 ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hSubMemPow : (sc.T ^ (2 * c₁ + 60))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨hsq, torsionPoints, hPl, hLogLePow_12⟩ := RevMeasureTheoryTheory.rangeIoiLeCard (by omega : 1 ≤ c) hC hsupp hOneLeLo hhi
  have h₀ : ∀ v, dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
      entropyFiltration w.A.toGaussianGeometry B') ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y Z ⊞₂
      entropyFiltration w.A.toGaussianGeometry B') ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := fun v =>
    hB c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hC J (ν v) (realInProof_57 v) B' Z hIndepIdentity_4
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (σ' : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (σ' : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hC J (ν v) (realInProof_57 v) _ hρ
  have hsmImpl := hValuationIdentity_2 c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hC lo hi hsupp hhi hLoLeHi_2 J ν hν hk hkT realInProof_57 σ'
    hσ1 realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hIndepIdentity_4
  have hK := ResidueFamilyEstimates.distLeAdd_23 (by omega : 0 < k) hν hs ht0Impl (R := R)
    (fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v))
    (fun v => subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N)
    (fun V : Box Q × Box N => zMod_2 V.1 V.2) boxGtZMod (e₀ := (sc.T ^ (2 * c₁ + 60))⁻¹)
    (e₁ := (sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ')
    (o := (sc.T ^ (2 * c₁ + 60))⁻¹) hε0 hε0
    (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) hIndepIdentity_4 h₀ hsmImpl
  have hHKInProof := RevMeasureTheoryTheory.powEqLog_3 w B' Z hIndepIdentity_4
  set F : ℝ := √(∑ α, Real.log (Q α)) with hArgIdentity
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry B') = F := by
    rw [hArgIdentity, ← hHKInProof, Real.sqrt_sq (valueNonneg _)]
  have hK' : dist ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
        (fun o => zMod_2 (B' o) (Z o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
      ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y Z ⊞₂
        entropyFiltration w.A.toGaussianGeometry B') ≤
      100 * ((sc.T ^ (2 * c₁ + 60))⁻¹ + √((sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * F / σ') +
        √(((sc.T ^ (2 * c₁ + 60))⁻¹ + (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') * (F + 1)) +
        (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') := by
    have hK2 := hK
    rw [hAddBound_16] at hK2
    exact hK2
  have cardInProof_126 : cN ≤ c := by omega
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hMulBound_26 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := invLeInv.2.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T :=
    one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ hMulBound_26) hβ) hMulBound_26
  have hY0Impl : (0 : ℝ) ≤ sc.Y := by
    have h1 := invLeInv.2.2.2.2.1
    have h2 := sc.logLe_2
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := pow_nonneg (by linarith) _
    linarith
  have encodeInProof_9 : (g.β * sc.T) ^ cN ≤ sc.G := le_trans (pow_le_pow_right₀ hBaseIdentity_4 cardInProof_126) hG
  have hMulEqMulNonneg_10 : ((σ' : ℝ) * sc.G * sc.T) ^ cN ≤ sc.ω.Λ := by
    have hG1Impl : (1 : ℝ) ≤ sc.G := le_trans (one_le_pow₀ hBaseIdentity_4) hG
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht1Impl hG1Impl) hMulBound_26
    exact le_trans (pow_le_pow_right₀ h1 cardInProof_126) hΛ
  obtain ⟨hy1, hy2⟩ := hN cN le_rfl w sc g (ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono cardInProof_126 invLeInv) encodeInProof_9 e st m l L q₀ N Q H
    (coefficientNormLeTrans_2 cardInProof_126 hTBound_2 hBaseIdentity_4 hY0Impl hC) lo hi hsupp hhi hLoLeHi_2 J ν hν hk hkT realInProof_57 σ'
    hσ1 realInProof_65 hMulLeCard hMulEqMulNonneg_10 R hR1 hR2Impl s hs realInProof_43 B' Z hIndepIdentity_4
  generalize hX : (FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y Z = pointSubmodule
    at hK' ⊢
  generalize hY : (FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
    (fun o => zMod_2 (B' o) (Z o)) = pointSubmodule_2 at hK' hy1 hy2
  generalize hFNotMemP : entropyFiltration w.A.toGaussianGeometry B' = matrixMvPolynomial_3 at hK'
  have htriImpl : radius pointSubmodule ≤ radius pointSubmodule_2 + dist (pointSubmodule_2 ⊞₂ matrixMvPolynomial_3) (pointSubmodule ⊞₂ matrixMvPolynomial_3) := by
    have h1 : radius pointSubmodule = dist matrixMvPolynomial_3 (pointSubmodule ⊞₂ matrixMvPolynomial_3) := by rw [boxMidIdentityEq, distIdentity_4]
    have h2 : radius pointSubmodule_2 = dist matrixMvPolynomial_3 (pointSubmodule_2 ⊞₂ matrixMvPolynomial_3) := by rw [boxMidIdentityEq, distIdentity_4]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hFinrankBound_3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hΘ α
      _ = Fintype.card σ * Θ := by simp
  have hSumMemUniv : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have hLogIdentity_3 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hPowEqLog_6 : F ^ 2 = ∑ α, Real.log (Q α) := by rw [← hAddBound_16]; exact hHKInProof
  have hcaseImpl : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ (m : ℝ) * 0.69 + 1 ≤ Θ ∧
      (m : ℝ) * 0.69 + 1 ≤ sc.T / 100) := by
    rcases isEmpty_or_nonempty σ with valuationCondition_93 | ⟨⟨α₀⟩⟩
    · left
      have := valuationCondition_93
      simp
    · right
      have hLogEqMulLeMulOfNonnegLeft_3 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hLogIdentity_3.le hm0
      exact ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, by linarith [(hLogLePow_12 α₀).trans (hΘ α₀)],
        by linarith [(hLogLePow_12 α₀).trans (hC.hLogBound_3 α₀)]⟩
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E : ℝ, E = (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / (σ' : ℝ) :=
    ⟨_, rfl⟩
  rw [← hBallIdentity_2] at hy1 hy2
  have hE0 : 0 ≤ E := by rw [hBallIdentity_2]; positivity
  have hPrimesGt : 1 ≤ √(σ' : ℝ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(σ' : ℝ) := Real.sqrt_le_sqrt ht1Impl
  have hByIdentity_496 : √(σ' : ℝ) ≤ σ' := by
    have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ σ')
    calc √(σ' : ℝ) = √(σ' : ℝ) * 1 := (mul_one _).symm
      _ ≤ √(σ' : ℝ) * √(σ' : ℝ) := mul_le_mul_of_nonneg_left hPrimesGt (Real.sqrt_nonneg _)
      _ = σ' := h
  have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hC.depth
  have hP0 : 0 ≤ 2 * (Fintype.card Pl : ℝ) * (hi ^ 2 * Real.log 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))
  have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hmn hP0]
  have hc4Impl : ((4000000 * (cN + 1) + 2 * cN + 160000 : ℕ) : ℝ) ≤ c := by
    exact_mod_cast (by omega : 4000000 * (cN + 1) + 2 * cN + 160000 ≤ c)
  push_cast at hc4Impl
  have hNatDegreeDistinct : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
  rcases hcaseImpl with hM0Impl | ⟨hM1, hHcase, hTm⟩
  · have hMap_2 : F ^ 2 ≤ 0 := by rw [hPowEqLog_6]; rw [hM0Impl] at hFinrankBound_3; linarith
    have hFMemDep : F = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hMap_2 (sq_nonneg F))
    have hPlNonneg : (Fintype.card Pl : ℝ) = 0 := le_antisymm (hPl.trans hM0Impl.le) (Nat.cast_nonneg _)
    have hSqrtEqMulNonneg : rangeIoi_4 sc.n st ≤ 0 := by rw [hM0Impl] at hsq; linarith
    have hMulEqDivNonneg : 0 ≤ 2 * rangeIoi_10 e sc.n st / (k * σ') := div_nonneg (by linarith) (by positivity)
    have hE1 : E ≤ cN / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * ((m   : ℝ) + 1) + 1 = 1 := by ring
      rw [hBallIdentity_2, hM0Impl, h0, mul_one]
      exact div_le_div_of_nonneg_left hNatDegreeDistinct (by linarith) hByIdentity_496
    have hRangeIoi_2 : rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 0 := by
      have hz : 2 * (Fintype.card   Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 = 0 := by
        rw [hPlNonneg]; ring
      rw [hz, add_zero, sub_nonpos]
      exact hSqrtEqMulNonneg.trans hMulEqDivNonneg
    have hfin := HrrHssTheory.powBoundInProof_948    (x := radius pointSubmodule) (y := radius pointSubmodule_2) (E := E)
      (P₀ := rangeIoi_4 sc.n st - 2 *  rangeIoi_10 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)
      (M := Fintype.card σ) (F :=   F) (t := σ') (T := sc.T)
      (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      hT2Impl le_rfl rfl ht1Impl (valueNonneg _) (valueNonneg _) hM0Impl hFMemDep hRangeIoi_2 hE0
      (by linarith [hy1]) (by linarith [htriImpl, hK'])
    have h2 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) ≤ c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * Θ     + 1 = 1 := by ring
      rw [hM0Impl, h0, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) = 2 * (cN / √(σ' : ℝ)) + 160000 / √(σ' : ℝ) := by ring
    linarith [hfin, h1, hE1, h2, h3]
  · obtain ⟨α₀⟩ : Nonempty σ :=
      Fintype.card_pos_iff.1 (by exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card σ))
    have hN1 : (1 : ℝ) ≤ N α₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α₀))
    have hT0Impl : (0 : ℝ) < sc.T := by linarith
    have hPowIdentity_920 : sc.T ^ c ≤ (Q α₀ : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg hT0Impl.le _) hN1) (hC.hLe_4 α₀)
    have hLogBound_37 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hT2Impl
    have logInProof_162 : (c : ℝ) * Real.log sc.T ≤ Real.log (Q α₀) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hT0Impl _) hPowIdentity_920
    have hcTImpl : (c : ℝ) ≤ sc.T / 69 := by
      have h1 := hC.hLogBound_3 α₀
      have h2 : (c : ℝ) * 0.69 ≤ (c : ℝ) * Real.log sc.T :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have hLeTransIdentity_73 : (cN : ℝ) ≤ sc.T / 69 := le_trans (by exact_mod_cast cardInProof_126) hcTImpl
    have hMaxEqLeMaxRight_2 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have hAddIdentity_352 : (m : ℝ) + 1 ≤ sc.T := by linarith
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    have hA0Impl : 0 ≤ (Fintype.card σ : ℝ) ^ 2 * Θ + 1 := by
      have := mul_nonneg (sq_nonneg (Fintype.card σ : ℝ)) hFrameIdentity_4
      linarith
    have hCardEqBy_25 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ 2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Fintype.card σ : ℝ))
      linarith
    have hE2Impl : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      rw [hBallIdentity_2]
      calc (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / σ'
          ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / σ' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hCardEqBy_25 hNatDegreeDistinct
        _ ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg hNatDegreeDistinct (by linarith)) (by linarith) hByIdentity_496
        _ = 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    have hMap_3 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      hE2Impl.trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) hNatDegreeDistinct) hA0Impl) hPrimesGt)
    obtain ⟨hA1, conjInProof_2, hF1Impl, onePointZMod_41, hyA, hyT⟩ := SubNonposSqrtOneTheory.oneLePow_38 (y2 := radius pointSubmodule_2 ^ 2 - E) hMaxEqLeMaxRight_2 hPl hm0
      hT2Impl hLogLePow_14 hSubMemPow hF0 hsq (by linarith [hy2]) (hPowEqLog_6 ▸ hFinrankBound_3) (hPowEqLog_6 ▸ hSumMemUniv) (Or.inr ⟨hM1, hHcase, hTm⟩)
    have hIndepGt_2 : E ≤ sc.T ^ 4 / 23 := by
      have hMulEqOne_2 : (Fintype.card σ : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hMaxEqLeMaxRight_2 hLogLePow_14 2
      have hLogBound_39 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ sc.T ^ 2 * sc.T + 1 := by
        have := mul_le_mul hMulEqOne_2 hAddIdentity_352 (by positivity) (by positivity)
        linarith
      have hMap_7 : E ≤ (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) := by
        rw [hBallIdentity_2]; exact div_le_self (by positivity) ht1Impl
      have h5 := mul_le_mul hLeTransIdentity_73 hLogBound_39 (by positivity) (by linarith)
      have hcoordEach_2 : sc.T ^ 1 ≤ sc.T ^ 4 := pow_le_pow_right₀ hMulBound_26 (by norm_num)
      rw [pow_one] at hcoordEach_2
      linarith [pow_nonneg hT0Impl.le 4]
    have hPointSubmoduleEqBy_3 : radius pointSubmodule_2 ≤ sc.T ^ 2 := by
      have hLogIdentity_13 : (4 : ℝ) ≤ sc.T ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) hT2Impl 2
      have hTT := mul_le_mul_of_nonneg_right hLogIdentity_13 (sq_nonneg sc.T)
      have h4 : radius pointSubmodule_2 ^ 2 ≤ (sc.T ^ 2) ^ 2 := by linarith [hyT, hIndepGt_2]
      exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 h4
    have hK1 : (1 : ℝ) ≤ (cN : ℝ) + 1 := by linarith
    have hIntegrableGtMul_2 : (Fintype.card σ : ℝ) ^ 2 * Θ + 1 ≤ ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      le_mul_of_one_le_left hA0Impl hK1
    have hfin := HrrHssTheory.powBoundInProof_597 (x := radius pointSubmodule) (y := radius pointSubmodule_2)
      (P₀ := rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + E)
      (A := ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) (F := F) (M := Fintype.card σ)
      (t := σ') (T := sc.T) (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      hT2Impl le_rfl rfl ht1Impl hMaxEqLeMaxRight_2 hF0 (valueNonneg _) (valueNonneg _) (by linarith) (by linarith) (by linarith) onePointZMod_41
      (by linarith [hy1]) (by linarith [hyA, hMap_3, mul_nonneg hNatDegreeDistinct hA0Impl]) hPointSubmoduleEqBy_3 (by linarith [htriImpl, hK'])
    have h2 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) ≤
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_right (show 4000000 * ((cN : ℝ) + 1) + 2 * cN ≤ c by linarith) hA0Impl
      linarith
    have h3 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) =
        4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    linarith [hfin, h1, hE2Impl, h2, h3]

end ArtinLSeries.BoxTileEstimates
