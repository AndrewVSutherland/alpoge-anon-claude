module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.LogBound2
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZeroInjective
public import P.RationalPointApproximation.FamilyOperations.DistLeAdd3
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeCoeffCondition
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.LoRpowNegOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

private theorem addLeMul_22 {T M F t ε : ℝ} (hT : 2 ≤ T) (hε : ε = ((T ^ 20)⁻¹) ^ 2)
    (hLogLePow_14 : M ≤ T) (hF0 : 0 ≤ F) (onePointZMod_41 : F ≤ T) (ht : T ^ 40 ≤ t) :
    100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t) ≤ 1 / T := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have memComplSingletonIff_4 : (2 : ℝ) ^ 18 ≤ T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
  have hu : T ^ 2 * 2 ^ 18 ≤ T ^ 20 := by
    have : T ^ 20 = T ^ 2 * T ^ 18 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left memComplSingletonIff_4 (by positivity)
  have hu0 : 0 < T ^ 20 := by positivity
  set s : ℝ := (T ^ 20)⁻¹ with hsdef
  have hs0 : 0 < s := inv_pos.2 hu0
  have hsuImpl : s * T ^ 20 = 1 := inv_mul_cancel₀ hu0.ne'
  have hu1 : 1 ≤ T ^ 20 := one_le_pow₀ coefficientNormInProof
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hu1
  have hPowIdentity_691 : s ^ 2 ≤ T * s := by nlinarith
  have ht0Impl : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1t : 1 / t ≤ s ^ 2 := by
    have hOrderBound : T ^ 40 = (T ^ 20) ^ 2 := by ring
    rw [hsdef, inv_pow, ← hOrderBound, one_div]
    exact inv_anti₀ (by positivity) ht
  have hAddDistinct_5 : 0 ≤ 1 / t := by positivity
  have conjInProof_2 : M * F ≤ T ^ 2 := by
    have := mul_le_mul hLogLePow_14 onePointZMod_41 hF0 (by linarith)
    nlinarith
  have hA : ε + 100 * M * F / t ≤ (11 * T * s) ^ 2 := by
    have e1 : 100 * M * F / t = 100 * (M * F) * (1 / t) := by ring
    have e2 : 100 * (M * F) * (1 / t) ≤ 100 * T ^ 2 * s ^ 2 := by
      have := mul_le_mul conjInProof_2 h1t hAddDistinct_5 (by positivity)
      nlinarith
    have e3Impl : s ^ 2 ≤ T ^ 2 * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) (by nlinarith)
    rw [e1, hε]
    nlinarith [e2, e3Impl]
  have hB : (ε + ε + 1 / t) * (F + 1) ≤ (3 * T * s) ^ 2 := by
    have e1 : ε + ε + 1 / t ≤ 3 * s ^ 2 := by rw [hε]; linarith
    have e2 : F + 1 ≤ 2 * T := by linarith
    have := mul_le_mul e1 e2 (by linarith) (by positivity)
    nlinarith
  have hA' : √(ε + 100 * M * F / t) ≤ 11 * T * s :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hB' : √((ε + ε + 1 / t) * (F + 1)) ≤ 3 * T * s :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have hfin : 1700 * T * s ≤ 1 / T := by
    rw [le_div_iff₀ hT0Impl]
    have : 1700 * T ^ 2 * s ≤ T ^ 20 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    nlinarith
  linarith [hε, hA', hB', hfin, h1t, hPowIdentity_691]

theorem existsNeZeroLo (hS : NeZeroMeasurableConditionCondition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      BoxTileEstimates.PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo' hi' : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') → hi' ≤ 19 / 10 * lo' → lo' ≤ hi' →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ v, (|ν v| : ℝ) ≤ H) →
    ∀ (t : ℝ≥0), sc.T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ lo' → 4 * hi' ≤ k * t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (t : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      radius ((aevalEqAlgebraMap hν (s, 1) t R fun v => BoxTileEstimates.subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y Z) ≤
        radius ((aevalEqAlgebraMap hν (s, 1) t R fun v => BoxTileEstimates.famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
          fun o => zMod_2 (B' o) (Z o)) + ResidueFamilyEstimates.oneInProof sc 4 := by
  obtain ⟨cBImpl, hB⟩ := BoxTileEstimates.BoxMeasureTheoryTheory.logBound_67 hS 40
  obtain ⟨cS, hValuationIdentity_2⟩ := BoxTileEstimates.existsNeZeroInjective_2 hS 40
  obtain ⟨matrixInProof_11, hR⟩ := BoxTileEstimates.RevMeasureTheoryTheory.powLeCoeffCondition hS 40
  refine ⟨cBImpl + cS + matrixInProof_11 + 40, ?_⟩
  intro c hc w sc g invLeInv hG σ Pl rInProof_4 _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo' hi' hsupp hhi hLoLeHi_2 J k ν hν hk
    hkT realInProof_57 t tendstoFilter_6 hTLeLo zeroLeCardDistinct hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hIndepIdentity_4
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.oneLtHaveIMem
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isPreconnectedInProof_12 : sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowIdentity_573 : sc.T ^ 40 ≤ (t : ℝ) := isPreconnectedInProof_12.trans tendstoFilter_6
  have ht1Impl : (1 : ℝ) ≤ (t : ℝ) := (one_le_pow₀ coefficientNormInProof).trans hPowIdentity_573
  have hCoeffEqAlgebraMap : (1 : ℝ≥0) ≤ t := by exact_mod_cast ht1Impl
  have ht0Impl : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos hCoeffEqAlgebraMap
  set ε : ℝ := (sc.T ^ 40)⁻¹ with univErase_21
  have hε0 : 0 ≤ ε := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (t : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hC J (ν v) (realInProof_57 v) _ hρ
  have hsmImpl := hValuationIdentity_2 c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hC lo' hi' hsupp hhi hLoLeHi_2 J ν hν hk hkT realInProof_57 t
    hCoeffEqAlgebraMap hTLeLo zeroLeCardDistinct hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hIndepIdentity_4
  have h₀ : ∀ v, dist ((BoxTileEstimates.famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
      entropyFiltration w.A.toGaussianGeometry B') ((BoxTileEstimates.subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y Z ⊞₂
      entropyFiltration w.A.toGaussianGeometry B') ≤ ε := fun v =>
    hB c (by omega) w sc g invLeInv hG e st m l L q₀ N Q H hC J (ν v) (realInProof_57 v) B' Z hIndepIdentity_4
  have hK := ResidueFamilyEstimates.distLeAdd_23 (by omega : 0 < k) hν hs ht0Impl (R := R)
    (fun v => BoxTileEstimates.famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v))
    (fun v => BoxTileEstimates.subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N)
    (fun V : Box Q × Box N => zMod_2 V.1 V.2) BoxTileEstimates.boxGtZMod (e₀ := ε)
    (e₁ := ε + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / t)
    (o := ε) hε0 hε0 (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) hIndepIdentity_4 h₀ hsmImpl
  have hHKInProof := BoxTileEstimates.RevMeasureTheoryTheory.powEqLog_3 w B' Z hIndepIdentity_4
  have hF0 : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry B') := valueNonneg _
  have hsq : √(∑ α, Real.log (Q α)) = radius (entropyFiltration w.A.toGaussianGeometry B') := by
    rw [← hHKInProof, Real.sqrt_sq hF0]
  rw [hsq] at hK
  have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumMemUniv : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have onePointZMod_41 : radius (entropyFiltration w.A.toGaussianGeometry B') ≤ sc.T := by
    have h2 : radius (entropyFiltration w.A.toGaussianGeometry B') ^ 2 ≤ sc.T ^ 2 := by
      rw [hHKInProof]
      have := mul_le_mul_of_nonneg_right hLogLePow_14 (by linarith : (0 : ℝ) ≤ sc.T / 100)
      nlinarith
    exact (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h2
  have harith := addLeMul_22 (ε := ε) hT2Impl (by rw [univErase_21]; ring) hLogLePow_14 hF0 onePointZMod_41 hPowIdentity_573
  generalize (FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => BoxTileEstimates.subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y Z = pointSubmodule
    at hK ⊢
  generalize (FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => BoxTileEstimates.famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
    (fun o => zMod_2 (B' o) (Z o)) = pointSubmodule_2 at hK ⊢
  generalize entropyFiltration w.A.toGaussianGeometry B' = matrixMvPolynomial_3 at hK harith
  have htriImpl : radius pointSubmodule ≤ radius pointSubmodule_2 + dist (pointSubmodule_2 ⊞₂ matrixMvPolynomial_3) (pointSubmodule ⊞₂ matrixMvPolynomial_3) := by
    have h1 : radius pointSubmodule = dist matrixMvPolynomial_3 (pointSubmodule ⊞₂ matrixMvPolynomial_3) := by rw [ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq, ArithmeticProofFramework.RadialMetricAction.distIdentity_4]
    have h2 : radius pointSubmodule_2 = dist matrixMvPolynomial_3 (pointSubmodule_2 ⊞₂ matrixMvPolynomial_3) := by rw [ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq, ArithmeticProofFramework.RadialMetricAction.distIdentity_4]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have hErrBound : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  linarith

end ArtinLSeries.BoxShearEstimates.LoRpowNegOneTheory
