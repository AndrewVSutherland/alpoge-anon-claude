module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeFilter
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.RationalPointProperty.ZModBound
public import P.ResidueBoxFamilies.RationalPointProperty.LogLeSqrt
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog
public import P.ResidueBoxFamilies.RationalPointProperty.AddBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets ArtinLSeries.RampProfiles

theorem rangeIoiGe_2 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroFreeHalfPlane.rangeIoi sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AtTopMeasureCondition sc q (a φ),
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ 4 ≤ 2 ^ e →
      Le (matrixZMod_14 𝓔 N (2 ^ e)) (famInProof_3 (toNNRealInProof_12 h) (κ * ⌈(toNNRealInProof_12 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : matrixInProof_2 κ m => 2 ^ e) v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ : matrixInProof_2 κ m => q) 0 fun α => J₀ α.1))
        (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N (toNNRealInProof_12 h) R) (ResidueFamilyEstimates.oneInProof sc 6) := by
  obtain ⟨hSide_7, hA⟩ := BaseRpowMulTheory.zModBound_2 hH
  obtain ⟨hPowBound_160, hB⟩ := BaseRpowMulTheory.logLeSqrt_2 hH
  obtain ⟨hSubringConditionPowBound, hF⟩ := BaseRpowMulTheory.existsNeZeroLog_11 hH
  refine ⟨max hSide_7 (max hPowBound_160 hSubringConditionPowBound), fun ce hce CsImpl => ?_⟩
  obtain ⟨CA, hA⟩ := hA ce (le_trans (le_max_left _ _) hce) CsImpl
  obtain ⟨CardBoxCondition, hB⟩ := hB ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce) CsImpl
  obtain ⟨submoduleExt, hF⟩ := hF ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce) CsImpl
  refine ⟨max CA (max CardBoxCondition submoduleExt), fun C hC => ?_⟩
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := hA C (le_trans (le_max_left _ _) hC)
  obtain ⟨cBImpl, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨cF, hF⟩ := hF C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max 2 (max isAdicCompleteIdeal_2 (max cBImpl cF)), ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS e q _ he heImpl hq hq' a ha J₀ 𝓔 hE hN
  have hCNotMemAdjoin : isAdicCompleteIdeal_2 ≤ max 2 (max isAdicCompleteIdeal_2 (max cBImpl cF)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCBound_2 : cBImpl ≤ max 2 (max isAdicCompleteIdeal_2 (max cBImpl cF)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcF : cF ≤ max 2 (max isAdicCompleteIdeal_2 (max cBImpl cF)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hc2Impl : 2 ≤ max 2 (max isAdicCompleteIdeal_2 (max cBImpl cF)) := le_max_left _ _
  have elimNode := fun v hvImpl => hA _ hCNotMemAdjoin B x w sc h η ε Θ m κ kl hMap N R hS e q he heImpl hq hq' a ha J₀ 𝓔 hE hN v hvImpl
  have hNormLeX := fun v hvImpl => hB _ hCBound_2 B x w sc h η ε Θ m κ kl hMap N R hS e q he heImpl hq hq' a ha J₀ 𝓔 hE hN v hvImpl
  have hHeIdentity_3 := fun v hvImpl => hF _ hcF B x w sc h η ε Θ m κ kl hMap N R hS e q he heImpl hq hq' a ha J₀ 𝓔 hE hN v hvImpl
  have hRangeBoundEqOnePoint : ∀ i : Fin 3, artinLSeriesFilter_2 i = some (-1) ∨ artinLSeriesFilter_2 i = some (-2) ∨ artinLSeriesFilter_2 i = none := by
    intro i
    fin_cases i <;> simp [artinLSeriesFilter_2]
  have listHeightLog : 0 < h := hS.hh
  have hϖ : 0 < toNNRealInProof_12 h := Real.toNNReal_pos.mpr (by positivity)
  have hptImpl : GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have hTBound_2 : (100 : ℝ) ≤ sc.T :=
    le_trans (by calc (100 : ℝ) = 10 ^ 2 := by norm_num
                    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hS.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans zero_le_one coefficientNormInProof
  have intermediateFieldInProof_131 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ coefficientNormInProof hc2Impl) hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hbase : ((toNNRealInProof_12 h : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have hByIdentity_8 : sc.T ≤ ((toNNRealInProof_12 h : ℝ≥0) : ℝ) := by
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left hTBound_2 hT0Impl]
  have hnum := BaseRpowMulTheory.addBound_311 sc hS.subfieldIdentity_2 _ hByIdentity_8
  unfold MvPolynomialIsHomogeneousCondition famInProof_3
  refine ArtinLSeries.FamilyOperations.actInProof (ArtinLSeries.FamilyOperations.actSmul (ArtinLSeries.FamilyOperations.actInProof_7 injectiveInProof_2 hptImpl (by norm_num) hϖ
    (fun i => elimNode (artinLSeriesFilter_2 i) (hRangeBoundEqOnePoint i)) (fun i => hNormLeX (artinLSeriesFilter_2 i) (hRangeBoundEqOnePoint i))
    (fun i => hHeIdentity_3 (artinLSeriesFilter_2 i) (hRangeBoundEqOnePoint i))) 3) ?_
  push_cast
  linarith

end ArtinLSeries.Base.BoxNeZeroTheory
