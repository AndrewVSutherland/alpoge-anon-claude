module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.RampProfiles.ZModBound
public import P.ResidueBoxFamilies.RampProfiles.LogLePow5
public import P.ResidueBoxFamilies.RampProfiles.LogLePow2
public import P.ResidueBoxFamilies.RampProfiles.EvalNeTop

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeHqTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter

open Classical

theorem logLePow_84 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ,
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
      Le (zMod_2 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (famInProof_3 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (famBox_5 r (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (famInProof_3 (Real.toNNReal (2 / 5 * h)) unpairPair fun v =>
      ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y))
        ((C * r * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1, hA⟩ := PowLeRpowLeRpowOfExponentLeTheory.zModBound_2 hH hT
  obtain ⟨e2, hB⟩ := PowLeRpowLeRpowOfExponentLeTheory.logLePow_75 hH hT
  obtain ⟨e3Impl, hF⟩ := PowLeRpowLeRpowOfExponentLeTheory.logLePow_77 hH hT
  obtain ⟨e4, hG⟩ := PowLeRpowLeRpowOfExponentLeTheory.evalNeTop hH hT
  refine ⟨max e1 (max e2 (max e3Impl e4)), fun ce hce => ?_⟩
  obtain ⟨C1, hA⟩ := hA ce (by omega)
  obtain ⟨C2Impl, hB⟩ := hB ce (by omega)
  obtain ⟨fEqFinrank, hF⟩ := hF ce (by omega)
  obtain ⟨logHeightDistinct, hG⟩ := hG ce (by omega)
  refine ⟨max C1 (max C2Impl (max fEqFinrank logHeightDistinct)), fun C hC A => ?_⟩
  obtain ⟨c1, hA⟩ := hA C (le_trans (le_max_left _ _) hC) A
  obtain ⟨c2, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) A
  obtain ⟨c3Impl, hF⟩ := hF C (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  obtain ⟨ofNatCond, hG⟩ := hG C (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  refine ⟨max c1 (max c2 (max c3Impl ofNatCond)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hη existsCongr hq hPowEqInvAnti_3 hq' sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hEnvIdentity S Q₀ Q₁ _ _ hAevalGtElim hQ1Impl hSymbol_4 unpairPairExistsCongr_3 unpairPairExistsCongr_2 unpairPairExistsCongr J R' hPowEqLeCeil hHRIdentity
  have elimNode := fun v hvImpl => hA c (by omega) Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hη existsCongr hq hPowEqInvAnti_3 hq' sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hEnvIdentity S Q₀ Q₁ hAevalGtElim hQ1Impl hSymbol_4 unpairPairExistsCongr_3 unpairPairExistsCongr_2 unpairPairExistsCongr J R' hPowEqLeCeil hHRIdentity v hvImpl
  have hideal_2 := fun v hvImpl => hB c (by omega) Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hη existsCongr hq hPowEqInvAnti_3 hq' sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hEnvIdentity S Q₀ Q₁ hAevalGtElim hQ1Impl hSymbol_4 unpairPairExistsCongr_3 unpairPairExistsCongr_2 unpairPairExistsCongr J R' hPowEqLeCeil hHRIdentity v hvImpl
  have scInProof_7 := fun v hvImpl => hF c (by omega) Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hη existsCongr hq hPowEqInvAnti_3 hq' sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hEnvIdentity S Q₀ Q₁ hAevalGtElim hQ1Impl hSymbol_4 unpairPairExistsCongr_3 unpairPairExistsCongr_2 unpairPairExistsCongr J R' hPowEqLeCeil hHRIdentity v hvImpl
  have hUnpairPairIdentity := hG c (by omega) Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hη existsCongr hq hPowEqInvAnti_3 hq' sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hEnvIdentity S Q₀ Q₁ hAevalGtElim hQ1Impl hSymbol_4 unpairPairExistsCongr_3 unpairPairExistsCongr_2 unpairPairExistsCongr J R' hPowEqLeCeil hHRIdentity
  have hRangeBoundEqOnePoint : ∀ i : Fin 3, artinLSeriesFilter_2 i = some (-1) ∨ artinLSeriesFilter_2 i = some (-2) ∨ artinLSeriesFilter_2 i = none := by
    intro i
    fin_cases i <;> simp [artinLSeriesFilter_2]
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hEnvIdentity.1
  have listHeightLog : 0 < h := lt_of_lt_of_le (pow_pos hLtOfLtOfLeIdentity c) hSet.hPowLeH
  have hϖ : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have hptImpl : GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  unfold famInProof_3
  refine ArtinLSeries.FamilyOperations.actInProof (ArtinLSeries.FamilyOperations.actSmul (ArtinLSeries.FamilyOperations.actInProof_7 injectiveInProof_2 hptImpl (by norm_num) hϖ
    (fun i => elimNode (artinLSeriesFilter_2 i) (hRangeBoundEqOnePoint i)) (fun i => hideal_2 (artinLSeriesFilter_2 i) (hRangeBoundEqOnePoint i))
    (fun i => scInProof_7 (artinLSeriesFilter_2 i) (hRangeBoundEqOnePoint i))) 3) ?_
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [h3, add_mul]
  linarith

end ArtinLSeries.RampProfiles.PowLeHqTheory
