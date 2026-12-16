module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.OrderReduction.ExistsMatrixNeZero4
public import P.ResidueBoxFamilies.OrderReduction.ExistsMatrixNeZero3
public import P.ResidueBoxFamilies.OrderReduction.ExistsMatrixNeZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {σ : Type}

def zMod_130 {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def zMod_132 {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

theorem existsMatrixNeZero_4 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → MatrixInProof} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 s : ℝ} (θ : ℝ≥0) (u : FamImpl w (∀ α, ZMod (q α))),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).SubringLamCondition m k₀ k₁) → (∀ α, (P' α).SubringLamCondition m k₀ k₁) → (∀ α, (P α).SubringLamCondition m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η K α),
      CondSuccCondition u (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    RationalPointInProof u R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η K) u lo U δ →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (q₁ α) (ofApply h η P' α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 u (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))) →
    distLeAdd u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ElimBoundHRData SubmoduleSystemMatrixCondition S₁ realInProof_39 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / realInProof_39)) + 20 ≤ S₁ → D ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 →
    ∃ st : mvPolynomialInProof_2 w sc h η (Sum.elim (matrixInProof_131 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / realInProof_39)) + 20) (o + (20 + 4 * θ) * realInProof_39) (ε + ResidueFamilyEstimates.artinLSeries_4 sc),
      st.y = ResidueFamilyEstimates.famZMod_8 θ qx u ∧
      (∀ (naturalInProof_43 : σ → ℕ) [∀ i, NeZero (naturalInProof_43 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ naturalInProof_43 i) →
        (∀ i, lo ≤ Real.log (naturalInProof_43 i) ∧ Real.log (naturalInProof_43 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.AtTopMeasureCondition sc (naturalInProof_43 i) (ofApply h η P i),
          Le zMod_130 (FamImpl.productSubmodules fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl) st.y
            ((δ + ResidueFamilyEstimates.oneInProof sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) ∧
      (∀ sqrtInProof_25 : ∀ i, NeZeroFamZModCellData w sc (q₃ i) (ofApply h η P i), (∀ i, ResidueFamilyEstimates.NeZeroSubmoduleZModData (sqrtInProof_25 i)) →
        Le zMod_132 st.y (FamImpl.productSubmodules fun i => (sqrtInProof_25 i).toFamImpl)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * toFunToLex ((sc.T ^ 9)⁻¹) S +
              ResidueFamilyEstimates.oneInProof sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨c₁, h₁⟩ := SumPiEquivProdPiMinLeMinRightTheory.existsMatrixNeZero_6
  obtain ⟨c₂, h₂⟩ := SumPiEquivProdPiMinLeMinRightTheory.existsMatrixNeZero_3
  obtain ⟨c₃, h₃⟩ := SumPiEquivProdPiMinLeMinRightTheory.existsMatrixNeZero_5
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 s θ u
    hGcdDvdRightIdentity_2 hMaxEqBy_12 hMaxEqBy_30 sqrtInProof_36 sqrtInProof_66 sqrtInProof_55 sqrtInProof_68 sqrtInProof_56 sqrtInProof_69 hMulLeMulOfNonnegLeftIdentity_4 hGcdDvdRightIdentity hPowIdentity_21 hAlgebraicIndepOn hPowEqRpowNonneg_11 sqrtInProof_41 hLogEqBy_121 hLogBound_89 hLogEqBy_132 hLogEqBy_63 hPowEqMulBound_2 hPowEqRpowNonneg_5 sqrtInProof_67 hLogIdentity_139 hLogEqBy_70 hLogInProof b1Impl sqrtInProof_61 hCardEqBy_70 sqrtInProof_51 sqrtInProof_57 sqrtInProof_40 leRflAddIdentityLe a32 sqrtInProof_43 sqrtInProof_71 sqrtInProof_34 sqrtInProof_70 b2Impl sqrtInProof_48
  obtain ⟨st, hst⟩ := h₁ (max c₁ (max c₂ c₃)) (le_max_left _ _) θ u hGcdDvdRightIdentity_2 hMaxEqBy_12 hMaxEqBy_30 sqrtInProof_36 sqrtInProof_66 sqrtInProof_55 sqrtInProof_68 sqrtInProof_56 sqrtInProof_69 hMulLeMulOfNonnegLeftIdentity_4 hGcdDvdRightIdentity hPowIdentity_21 hAlgebraicIndepOn hPowEqRpowNonneg_11 sqrtInProof_41 hLogEqBy_121 hLogBound_89 hLogEqBy_132 hLogEqBy_63 hPowEqMulBound_2 hPowEqRpowNonneg_5 sqrtInProof_67 hLogIdentity_139 hLogEqBy_70 hLogInProof b1Impl sqrtInProof_61 hCardEqBy_70 sqrtInProof_51 sqrtInProof_57 sqrtInProof_40 leRflAddIdentityLe a32 sqrtInProof_43 sqrtInProof_71 sqrtInProof_34 sqrtInProof_70 b2Impl sqrtInProof_48
  refine ⟨st, hst, ?_, ?_⟩
  · rw [hst]
    exact h₂ (max c₁ (max c₂ c₃)) ((le_max_left _ _).trans (le_max_right _ _)) θ u hGcdDvdRightIdentity_2 hMaxEqBy_12 hMaxEqBy_30 sqrtInProof_36 sqrtInProof_66 sqrtInProof_55 sqrtInProof_68 sqrtInProof_56 sqrtInProof_69 hMulLeMulOfNonnegLeftIdentity_4 hGcdDvdRightIdentity hPowIdentity_21 hAlgebraicIndepOn hPowEqRpowNonneg_11 sqrtInProof_41 hLogEqBy_121 hLogBound_89 hLogEqBy_132 hLogEqBy_63 hPowEqMulBound_2 hPowEqRpowNonneg_5 sqrtInProof_67 hLogIdentity_139 hLogEqBy_70 hLogInProof sqrtInProof_61 hCardEqBy_70 sqrtInProof_51 sqrtInProof_57 sqrtInProof_40 leRflAddIdentityLe a32 sqrtInProof_43 sqrtInProof_71 sqrtInProof_34 sqrtInProof_70 sqrtInProof_48
  · rw [hst]
    exact h₃ (max c₁ (max c₂ c₃)) ((le_max_right _ _).trans (le_max_right _ _)) θ u hGcdDvdRightIdentity_2 hMaxEqBy_12 hMaxEqBy_30 sqrtInProof_36 sqrtInProof_66 sqrtInProof_55 sqrtInProof_68 sqrtInProof_56 sqrtInProof_69 hMulLeMulOfNonnegLeftIdentity_4 hGcdDvdRightIdentity hPowIdentity_21 hAlgebraicIndepOn hPowEqRpowNonneg_11 sqrtInProof_41 hLogEqBy_121 hLogBound_89 hLogEqBy_132 hLogEqBy_63 hPowEqMulBound_2 hPowEqRpowNonneg_5 sqrtInProof_67 hLogIdentity_139 hLogEqBy_70 hLogInProof sqrtInProof_61 hCardEqBy_70 sqrtInProof_51 sqrtInProof_57 sqrtInProof_40 leRflAddIdentityLe a32 sqrtInProof_43 sqrtInProof_71 sqrtInProof_34 sqrtInProof_70 sqrtInProof_48

end ArtinLSeries.CutOutInWeightImpl
