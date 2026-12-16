module
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.LogBound2
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZeroSubmodule
public import P.BoxTileEstimates.TiledBoxFamilies.TopLeSum
public import P.BoxTileEstimates.TiledBoxFamilies.BoxGtPow
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroLeTow
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

theorem boxGt_2 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      (∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
        dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
            entropyFiltration w.A.toGaussianGeometry B')
          ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : MixedSampleSpace → Box N, IsUniformLocal Z →
        |radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ^ 2 - rangeIoi_4 sc.n st| ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : MixedSampleSpace → Box N, IsUniformLocal Z → ∀ B : FamElimInrDepNilData, B.Is Z → radius (B.top w.A.toGaussianGeometry) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, rangeIoi_2 sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          conePairing ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) ∧
      (∀ Z : MixedSampleSpace → Box N, IsUniformLocal Z →
        w.IsHomogeneousSubalgebraCondition ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹) ∧
      (∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.AtTopMeasureCondition sc (Q' α) (st α),
          FamilyOperations.CondSuccCondition (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N)
            (subInProof_30 e (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c1, h1⟩ := BoxMeasureTheoryTheory.logBound_67 hS c₁
  obtain ⟨c2, h2⟩ := BoxMeasureTheoryTheory.existsNeZeroSubmodule_4 hS c₁
  obtain ⟨c3Impl, h3⟩ := BoxMeasureTheoryTheory.topLeSum hS c₁
  obtain ⟨ofNatCond, h4⟩ := BoxMeasureTheoryTheory.boxGtPow_2 hS c₁
  obtain ⟨ofNatCond_2, h5⟩ := BoxMeasureTheoryTheory.existsNeZero_2 hS c₁
  refine ⟨max c1 (max c2 (max c3Impl (max ofNatCond ofNatCond_2))), ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu
  exact ⟨h1 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h2 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h3 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h4 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h5 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu⟩

theorem PrimePrimeLogPosTilesData.mono {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c' sc g)
    {Pl rInProof_4 σ : Type} [Fintype σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    {H : ℝ} (h : PrimePrimeLogPosTilesData c' sc g e st m l L q₀ N Q H) : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hR.2.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hpowImpl : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  have hPrimeFactorsIdentity : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hBaseIdentity_4 hcc
  have hH : 0 ≤ H := le_trans zero_le_one h.oneBound_4
  refine { h with
    posCardLe := fun α => le_trans (mul_le_mul_of_nonneg_left hpowImpl (by positivity)) (h.posCardLe α)
    hLe_4 := fun α => le_trans (mul_le_mul_of_nonneg_left hpowImpl (Nat.cast_nonneg _)) (h.hLe_4 α)
    hPowBound_17 := fun α => ?_
    tilesInProof := fun π => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPrimeFactorsIdentity hH) zero_le_one) (Nat.cast_nonneg _)) (h.tilesInProof π) }
  rcases le_total 0 (sc.Y ^ sc.n) with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_left hPrimeFactorsIdentity hY) (h.hPowBound_17 α)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (pow_nonneg (le_trans zero_le_one hBaseIdentity_4) _))
      (Nat.cast_nonneg _)

theorem neZeroLeMul (hS : NeZeroMeasurableConditionCondition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, NeZeroFamZModCellData w sc (N α) (st α)) (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData →
      ArtinLSeriesCondition_2 e N (|u| * CoprimeSupportSupMatrixToEData) 1 →
      FamilyOperations.CondSuccCondition (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) (famBox e (fun α => (ζ α).toFamImpl) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + 10 / sc.T)) := by
  obtain ⟨c₀, h₀⟩ := BoxMeasureTheoryTheory.neZeroLeTow hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hR.2.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact h₀ w sc g (ParWidthFactorialBoundTestData.mono hc hR) ((pow_le_pow_right₀ hBaseIdentity_4 hc).trans hG) e st m l L q₀ N Q H
    (hC.mono hc hR)

end ArtinLSeries.BoxTileEstimates
