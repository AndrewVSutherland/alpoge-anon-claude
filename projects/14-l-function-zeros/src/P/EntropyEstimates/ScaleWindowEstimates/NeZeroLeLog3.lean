module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.ExpMulPos
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog4
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLog_8 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, qInProof * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
    ∀ J' : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q' α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (ξ : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q')) (y : FamImpl w (CoeffEvalCondition 𝓔 N)) (δ : ℝ), Le (zMod_19 1) ξ y δ →
    ∀ (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q'), IsUniformLocal X → IsUniformLocal B →
      conePairing (ξ.Y B) ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) - δ * Θ ^ C -
               ResidueFamilyEstimates.oneInProof sc 5 * (1 + FamilyOperations.submoduleInProof_46 ξ + FamilyOperations.submoduleInProof_46 y) ≤
        conePairing (y.Y X) ((arithmeticSearchHeights 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X) := by
  classical
  obtain ⟨C₁, c₁, hBs⟩ := RpowLeRpowRLeTheory.neZeroLeLog_14 hH
  obtain ⟨C₂, c₂, hMdImpl⟩ := RpowLeRpowRLeTheory.neZeroLeLog_7 hH
  refine ⟨max (max C₁ C₂) 4, max c₁ c₂, ?_⟩
  intro w sc g hMaxEqBy_2 ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q _ hQ hLogLePow_11 J Q' _ hQ' hLogLePow_19 hQInProof_13 J'
    ξ y δ hLe X B hXLeExp hBuImpl
  have hC₁ : C₁ ≤ max (max C₁ C₂) 4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have submoduleMatrix_21 : 4 ≤ max (max C₁ C₂) 4 := le_max_right _ _
  have hLeMaxLeftIdentity_23 := hBs _ _ hC₁ (le_max_left c₁ c₂) w sc g hMaxEqBy_2 ε Θ r κ m N ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15
    Q' hQ' hLogLePow_19 J'
  have hMod := hMdImpl _ _ hC₂ (le_max_right c₁ c₂) w sc g hMaxEqBy_2 ε Θ r κ m N ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15
    Q hQ hLogLePow_11 J Q' hQ' hLogLePow_19 J'
  have hPowEqBy := hMaxEqBy_2.subfieldIdentity_2.1
  set G' : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q') := FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hG'
  set W' := arithmeticSearchHeights (N := N) 𝓔 fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hW'
  set W := arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hW
  obtain ⟨B₀, hP1InProof_2, hPowBound_119⟩ := ResidueGeometry.isRatLeSqrt (AffineHeightSubfieldCondition (κ := κ) Q') hXLeExp.1
  have hIndepIffIdentity_22 : IsUniformLocal (pairVariables B₀ X) := indepIff.2 ⟨hP1InProof_2, hXLeExp, hPowBound_119⟩
  set BtImpl : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q' := fun o => zMod_19 1 (B₀ o) (X o) with hBt
  have hByIdentity_380 : IsUniformLocal (pairVariables BtImpl X) := by
    let e : AffineHeightSubfieldCondition (κ := κ) Q' × CoeffEvalCondition 𝓔 N ≃ AffineHeightSubfieldCondition (κ := κ) Q' × CoeffEvalCondition 𝓔 N :=
      { toFun := fun p => (zMod_19 1 p.1 p.2, p.2)
        invFun := fun p => (zMod_19 (-1) p.1 p.2, p.2)
        left_inv := fun p => by ext α <;> simp [zMod_19]
        right_inv := fun p => by ext α <;> simp [zMod_19] }
    exact IsUniformLocal.comp hIndepIffIdentity_22 (ResidueGeometry.uniqueApplySymmApply e)
  have hIsUnitEqMatrix_3 : IsUniformLocal BtImpl := (indepIff.1 hByIdentity_380).1
  have hIndepEqIndepIff_12 : Indep BtImpl X := (indepIff.1 hByIdentity_380).2.2
  have hDistIdentity_15 : dist (ξ.Y B₀ ⊞₂ y.Y X) (ξ.Y BtImpl ⊞₂ y.Y X) ≤ δ := hLe.2 B₀ X hIndepIffIdentity_22
  have hδ : 0 ≤ δ := le_trans dist_nonneg hDistIdentity_15
  set F : w.A.M.F := entropyFiltration w.A.toGaussianGeometry B₀ with hF
  have hHImpl : dist (G'.Y BtImpl ⊞₂ F) (W'.Y X ⊞₂ F) ≤ ResidueFamilyEstimates.oneInProof sc 4 := hLeMaxLeftIdentity_23 B₀ X hIndepIffIdentity_22
  have argumentInProof_6 : dist (W.Y X) (W'.Y X) ≤ ResidueFamilyEstimates.oneInProof sc 4 := hMod X hXLeExp
  have linkInProof_3 : IsPolarToInvariants F := matrixCondition hP1InProof_2.1
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer B₀ F := submoduleMatrix_3 hP1InProof_2.1
  have hMeanIdentity_4 : IsPolarToInvariants (ξ.Y B₀) := matrixCondition_2 (A := w.A) (ξ.mean B₀ hP1InProof_2)
  have hMatrixConditionEqBy_10 : IsPolarToInvariants (ξ.Y B₀ ⊞₂ F) := by
    refine matrixCondition_2 (A := w.A) ?_
    rw [L2Filtration.addIdentity, ξ.mean B₀ hP1InProof_2, linkInProof_3.eNNRealLeBall, add_zero]
  have colIdentityMemValuationSubring := (distIdentity_2 hPowBound_119 hMeanIdentity_4 linkInProof_3 hMatrixConditionEqBy_10 (ξ.fix B₀ hP1InProof_2) hSubmoduleMatrixIdentity (y.fix X hXLeExp) (W'.fix X hXLeExp)).2.1
  have BinaryPolynomialImpl := (distIdentity_2 hPowBound_119 hMeanIdentity_4 linkInProof_3 hMatrixConditionEqBy_10 (ξ.fix B₀ hP1InProof_2) hSubmoduleMatrixIdentity (y.fix X hXLeExp) (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 X)).2.1
  rw [boxEqTop, matrixEqZero, add_zero] at BinaryPolynomialImpl
  have hMatrixConditionIdentity_16 : IsPolarToInvariants (ξ.Y BtImpl) := matrixCondition_2 (A := w.A) (ξ.mean BtImpl hIsUnitEqMatrix_3)
  have hMatrixConditionIdentity_7 : IsPolarToInvariants (G'.Y BtImpl) := matrixCondition_2 (A := w.A) (G'.mean BtImpl hIsUnitEqMatrix_3)
  have hMatrixConditionEqBy_6 : IsPolarToInvariants (ξ.Y BtImpl ⊞₂ G'.Y BtImpl) := by
    refine matrixCondition_2 (A := w.A) ?_
    rw [L2Filtration.addIdentity, ξ.mean BtImpl hIsUnitEqMatrix_3, G'.mean BtImpl hIsUnitEqMatrix_3, add_zero]
  have subIff := (distIdentity_2 hIndepEqIndepIff_12 hMatrixConditionIdentity_16 hMatrixConditionIdentity_7 hMatrixConditionEqBy_6 (ξ.fix BtImpl hIsUnitEqMatrix_3) (G'.fix BtImpl hIsUnitEqMatrix_3) (y.fix X hXLeExp)
    (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 X)).2.1
  rw [boxEqTop, matrixEqZero, add_zero] at subIff
  set Y := ξ.Y B₀ ⊞₂ y.Y X with hY
  have P1' : conePairing Y (W'.Y X ⊞₂ F) = conePairing (ξ.Y B₀) F + conePairing (y.Y X) (W'.Y X) := by
    rw [boxMidIdentityEq (W'.Y X) F]
    exact colIdentityMemValuationSubring
  have i1Impl := matrixLeDist_2 Y (G'.Y BtImpl ⊞₂ F) (W'.Y X ⊞₂ F)
  rw [P1'] at i1Impl
  have i2Impl := matrixBound Y (G'.Y BtImpl) F
  have i3Impl := matrixLeDist_2 (G'.Y BtImpl) Y (ξ.Y BtImpl ⊞₂ y.Y X)
  rw [matrixIdentity (G'.Y BtImpl) Y, matrixIdentity (G'.Y BtImpl) (ξ.Y BtImpl ⊞₂ y.Y X), subIff] at i3Impl
  have i4Impl := matrixLeDist_2 (y.Y X) (W.Y X) (W'.Y X)
  have transcendentalAlgebraMap_9 : conePairing (ξ.Y BtImpl) (G'.Y BtImpl) = conePairing (ξ.Y B) (G'.Y B) := RpowLeRpowRLeTheory.matrixIdentity_729 ξ G' BtImpl B hIsUnitEqMatrix_3 hBuImpl
  have hLtOfLtOfLeIdentity_8 : FamilyOperations.submoduleInProof_46 ξ = radius (ξ.Y B₀) := FamilyOperations.submoduleIdentity_5 ξ B₀ hP1InProof_2
  have hny : FamilyOperations.submoduleInProof_46 y = radius (y.Y X) := FamilyOperations.submoduleIdentity_5 y X hXLeExp
  have logInProof_151 : radius Y ≤ FamilyOperations.submoduleInProof_46 ξ + FamilyOperations.submoduleInProof_46 y := by
    rw [hLtOfLtOfLeIdentity_8, hny]
    exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.spanLeCard (ξ.Y B₀) (y.Y X)
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hAddSubgroupDistinct : radius (G'.Y BtImpl) ≤ Θ ^ (max (max C₁ C₂) 4) :=
    (RpowLeRpowRLeTheory.famProductSubmodules_2 hMaxEqBy_2.subfieldIdentity_2 hS J' BtImpl hIsUnitEqMatrix_3).trans (pow_le_pow_right₀ hOneStrictBound_2 submoduleMatrix_21)
  have hs0 : 0 ≤ FamilyOperations.submoduleInProof_46 ξ + FamilyOperations.submoduleInProof_46 y := by
    rw [hLtOfLtOfLeIdentity_8, hny]
    exact add_nonneg (valueNonneg _) (valueNonneg _)
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hPowEqBy
  have hBijectiveKerEqSpanEq : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := Real.rpow_nonneg hT0Impl _
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl _
  have hErrBound := RpowLeRpowRLeTheory.mulBoundInProof_250 sc hPowEqBy
  have b1Impl : radius Y * dist (G'.Y BtImpl ⊞₂ F) (W'.Y X ⊞₂ F) ≤ (FamilyOperations.submoduleInProof_46 ξ + FamilyOperations.submoduleInProof_46 y) * ResidueFamilyEstimates.oneInProof sc 4 :=
    mul_le_mul logInProof_151 hHImpl dist_nonneg hs0
  have b3Impl : radius (G'.Y BtImpl) * dist Y (ξ.Y BtImpl ⊞₂ y.Y X) ≤ Θ ^ (max (max C₁ C₂) 4) * δ :=
    mul_le_mul hAddSubgroupDistinct hDistIdentity_15 dist_nonneg (by positivity)
  have b4Impl : radius (y.Y X) * dist (W.Y X) (W'.Y X) ≤ FamilyOperations.submoduleInProof_46 y * ResidueFamilyEstimates.oneInProof sc 4 := by
    rw [hny]
    exact mul_le_mul_of_nonneg_left argumentInProof_6 (valueNonneg _)
  have pointSubmoduleLePow : (FamilyOperations.submoduleInProof_46 ξ + FamilyOperations.submoduleInProof_46 y) * (2 * ResidueFamilyEstimates.oneInProof sc 4) ≤ (FamilyOperations.submoduleInProof_46 ξ + FamilyOperations.submoduleInProof_46 y) * ResidueFamilyEstimates.oneInProof sc 5 :=
    mul_le_mul_of_nonneg_left hErrBound hs0
  have phiInProof : 0 ≤ FamilyOperations.submoduleInProof_46 y * ResidueFamilyEstimates.oneInProof sc 4 := mul_nonneg (by rw [hny]; exact valueNonneg _) hBijectiveKerEqSpanEq
  have phiInProof_2 : 0 ≤ FamilyOperations.submoduleInProof_46 ξ * ResidueFamilyEstimates.oneInProof sc 4 := mul_nonneg (by rw [hLtOfLtOfLeIdentity_8]; exact valueNonneg _) hBijectiveKerEqSpanEq
  have a1 := abs_le.1 i1Impl
  have a3 := abs_le.1 i3Impl
  have a4Impl := abs_le.1 i4Impl
  rw [← transcendentalAlgebraMap_9]
  nlinarith [a1.1, a1.2, a3.1, a3.2, a4Impl.1, a4Impl.2]

end ArtinLSeries.Filter
