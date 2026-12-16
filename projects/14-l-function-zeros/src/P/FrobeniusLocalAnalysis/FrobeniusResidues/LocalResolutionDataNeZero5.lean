module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ResidualByPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.AtTopAlgebraMap2
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.IsOpenMemTarget
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.MulSemiringActionUpdate
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ToExtLeMatrix
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_233 {R : Type*} [MetricSpace R] [RadialMetricAction R] [IsCompleteCAT0 R] (a b c yb ub matrixBoundMetricSpace : R) (θ MvPolynomialAevalCondition_8 e : ℝ)
    (hip : conePairing a b = conePairing yb ub) (hdy : dist a yb ≤ θ) (hdu : dist b c ≤ θ) (hst : conePairing yb c ≤ conePairing yb matrixBoundMetricSpace + θ)
    (hnb : radius b ≤ MvPolynomialAevalCondition_8) (hny : radius yb ≤ MvPolynomialAevalCondition_8) (he : θ + MvPolynomialAevalCondition_8 * θ + MvPolynomialAevalCondition_8 * θ ≤ e) : conePairing yb ub ≤ conePairing yb matrixBoundMetricSpace + e := by
  have f1 := RadialMetricAction.matrixLeDist_2 b a yb
  have f2 := RadialMetricAction.matrixLeDist_2 yb b c
  rw [RadialMetricAction.matrixIdentity a b] at hip
  rw [RadialMetricAction.matrixIdentity b yb] at f1
  have g1 : radius b * dist a yb ≤ MvPolynomialAevalCondition_8 * θ := mul_le_mul hnb hdy dist_nonneg (le_trans (RadialMetricAction.valueNonneg b) hnb)
  have g2 : radius yb * dist b c ≤ MvPolynomialAevalCondition_8 * θ := mul_le_mul hny hdu dist_nonneg (le_trans (RadialMetricAction.valueNonneg yb) hny)
  have h1 := (abs_le.1 f1).2
  have h2 := (abs_le.1 f2).2
  linarith

theorem powBoundInProof_1316 {Z : ℝ} (hZImpl : 2 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have hZ0 : 0 < Z := by linarith
  have hb : 1 ≤ Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hPowEqLeSelfPow_34 : 4 ≤ Z ^ 2 := by nlinarith
  have hpowImpl : Z ^ (k + κ + 6) = Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by ring
  have hk : 0 < Z ^ k := pow_pos hZ0 k
  have hD : 0 < Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by positivity
  calc (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹
        = (1 + 2 * Z ^ (κ + 4)) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by rw [hpowImpl]; ring
    _ ≤ (Z ^ (κ + 4) * Z ^ 2) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hPowEqLeSelfPow_34 (le_trans zero_le_one hb)]
    _ = (Z ^ k)⁻¹ := by
        have : Z ^ (κ + 4) * Z ^ 2 ≠ 0 := by positivity
        field_simp

open Classical in
theorem localResolutionDataNeZero_11 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.matrixPolynomialIdentity F F' t q X ≤
        E.matrixPolynomialIdentity F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨mvPolynomialBound, hC⟩ := ringHomDistinct (L := L)
  obtain ⟨countableMvPolynomial, hM⟩ := MulSemiringActionUpdateTheory.atTopAlgebraMap hH κ
  obtain ⟨cN, hN⟩ := MulSemiringActionUpdateTheory.isOpenMemTarget hH κ (k + κ + 6)
  obtain ⟨cBImpl, hB⟩ := MulSemiringActionUpdateTheory.dualInProof_3 hH κ
  obtain ⟨cS, hS⟩ := MulSemiringActionUpdateTheory.toExtLeMatrix hH κ (k + κ + 6)
  refine ⟨mvPolynomialBound + countableMvPolynomial + cN + cBImpl + cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1
    hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  have epInProof_3 : ∀ c' : ℕ, c' ≤ mvPolynomialBound + countableMvPolynomial + cN + cBImpl + cS → E.SubringLamCondition c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  obtain ⟨v, hv0Impl, hv1, hDegIdentity_2⟩ := hC E (epInProof_3 mvPolynomialBound (by omega)) τ τ' hkerImpl
  obtain ⟨-, algebraMapInProof_147⟩ := hM E (epInProof_3 countableMvPolynomial (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF'
    sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  obtain ⟨hdy, hdu⟩ := hN E (epInProof_3 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF'
    sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl v hv0Impl hv1 hDegIdentity_2
  obtain ⟨hny, hnuImpl⟩ := hB E (epInProof_3 cBImpl (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF'
    sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  have hst := hS E (epInProof_3 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF'
    sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  obtain ⟨-, hn2, hip⟩ := algebraMapInProof_147 v
  have hZp : (0 : ℝ) ≤ E.Z ^ (κ + 4) := by positivity
  have hsq : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
  rw [hsq] at hny hnuImpl
  have hPowLePowIffLeftIdentity := (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) hZp two_ne_zero).1 hny
  have hIsUnitEqMapNonunit := (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) hZp two_ne_zero).1 hnuImpl
  have h1 : (fun z => E.idealInclusion (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      fun z => E.idealInclusion (F (t z).1) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [intermediateFieldAdjoin_54]
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx; simp [htx]
      · rw [Function.update_of_ne hzx]
  have h2 : (fun z => E.idealInclusion (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y := by
    funext z
    simp only [artinLSeriesLocalResolutionData_5]
    by_cases hzx : z = x
    · subst hzx; simp [Function.update_apply, hxy, intermediateFieldAdjoin_54]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update_apply, hzx, htx]
      · simp [Function.update_apply, hzx, hzy]
  have hR : E.matrixPolynomialIdentity F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X =
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X))
        (E.S.polynomialIdentity (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X)) := by
    unfold matrixPolynomialIdentity
    rw [h1, h2]
  rw [hR]
  exact matrixBound_233 _ _ _ _ _ _ _ _ _ hip hdy hdu hst (hn2.trans_le hIsUnitEqMapNonunit) hPowLePowIffLeftIdentity (powBoundInProof_1316 hZ2 k κ)

end ArtinLSeries.LocalResolutionData

end
