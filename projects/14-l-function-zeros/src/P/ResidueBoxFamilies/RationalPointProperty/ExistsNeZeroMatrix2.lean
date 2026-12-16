module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog3
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroMatrix3
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroMatrix
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroMatrix4
public import P.ResidueBoxFamilies.RationalPointProperty.Mono
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets

theorem existsNeZeroMatrix (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData)
    (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N], ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (matrixInProof_2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc Q ((matrixInProof_128 η m α.2).of_applyInProof h η),
          Le (matrixZMod_14 𝓔 N Q) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R)
            (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ cs ≤ N →
          ((CsImpl : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 hS.normLePow kl kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
          Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) e₁) →
      distLeAdd (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) S Λ e → RationalPointInProof (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) R' D o →
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η) (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + ResidueFamilyEstimates.oneInProof sc 9) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ cs ≤ N →
          ((CsImpl : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 hS.normLePow kl kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le zMod_2 (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (e₁ + ResidueFamilyEstimates.oneInProof sc 9)) ∧
        distLeAdd (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) S (Λ + 2) (e + ResidueFamilyEstimates.oneInProof sc 9) ∧
        RationalPointInProof (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨a₀, hA⟩ := MPosBaseTheory.existsNeZeroMatrix_21 hH
  obtain ⟨u₀, hU⟩ := MPosBaseTheory.existsNeZeroMatrix_11 hH
  obtain ⟨r₀, naturalInProof_41⟩ := MPosBaseTheory.existsNeZeroMatrix_8 hH
  refine ⟨max a₀ (max u₀ r₀), fun ce hce CsImpl cs => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA ce (le_of_max_le_left hce) CsImpl cs
  obtain ⟨C₂, c₂, h₂⟩ := hU ce (le_of_max_le_left (le_of_max_le_right hce)) CsImpl cs
  obtain ⟨C₃, c₃, h₃⟩ := naturalInProof_41 ce (le_of_max_le_right (le_of_max_le_right hce)) CsImpl cs
  refine ⟨max C₁ (max C₂ C₃), max c₁ (max c₂ c₃), ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS 𝓔 hE U δ e₁ S Λ e R' D o H1 H2 H3Impl CharZeroIsAlgClosedCondition_2 PolynomialIsAlgebraicCondition CharZeroIsAlgClosedCondition_6 hSqrtEqBy_5 IndepMatrixCondition DegreeEqOneIffMulEqZeroIffRightTheory CanonicalFgSpanIffFgSpanFinsetTheory CardFinsuppAntidiagNatEqChooseTheory AlgebraMapEqOfIntegralValuationLeTheory
    hPowBound_120 RankFunCardinalLeRankTheory CardAlgHomLeFinrankOfInjectiveTheory leOfMaxLeRight_3 leOfMaxLeRight_2 leOfMaxLeRight leOfMaxLeRight_4
  have hx : 0 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by omega) (hS.hLe_33.trans hS.isDedekindDomainNeIsIntegral.addBound_6)
    have h3 : ((1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 h2
    norm_num at h3
    linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.subfieldIdentity_2.1
  have hh1Impl : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.leTransLe
  have hpre : (0 : ℝ) ≤ (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl := by positivity
  have hMaxBound_12 : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c' ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    fun c' hc' => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hhT hc') hpre) H1
  have hNeZeroEqPow : ∀ c' : ℕ, ∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) →
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c' ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q →
      Real.log Q ≤ U →
      ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc Q ((matrixInProof_128 η m α.2).of_applyInProof h η),
        Le (matrixZMod_14 𝓔 N Q) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R)
          (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m))) := by
    intro c' Q _ hk _ hlo hupImpl J
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    refine leOfMaxLeRight_3 Q hk (le_trans H1 ?_) hlo hupImpl J
    rw [← Real.exp_log hQ]
    exact Real.exp_le_exp.2 hlo
  have hS₁ := hS.mono hx (C' := C₁) (c' := c₁) (le_max_left _ _) (le_max_left _ _)
  have hS₂ := hS.mono hx (C' := C₂) (c' := c₂) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have hMvPolynomialIdentity_13 := hS.mono hx (C' := C₃) (c' := c₃) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have A := h₁ B x w sc h η ε Θ m κ kl hMap N R hS₁ 𝓔 hE U δ e₁ S Λ e R' D o
    (hMaxBound_12 c₁ (le_max_left _ _)) H2 H3Impl CharZeroIsAlgClosedCondition_2 PolynomialIsAlgebraicCondition CharZeroIsAlgClosedCondition_6 hSqrtEqBy_5 IndepMatrixCondition DegreeEqOneIffMulEqZeroIffRightTheory CanonicalFgSpanIffFgSpanFinsetTheory CardFinsuppAntidiagNatEqChooseTheory AlgebraMapEqOfIntegralValuationLeTheory hPowBound_120 RankFunCardinalLeRankTheory CardAlgHomLeFinrankOfInjectiveTheory (hNeZeroEqPow c₁) leOfMaxLeRight_2 leOfMaxLeRight leOfMaxLeRight_4
  have mvPolynomialInProof_6 := h₂ B x w sc h η ε Θ m κ kl hMap N R hS₂ 𝓔 hE U δ e₁ S Λ e R' D o
    (hMaxBound_12 c₂ ((le_max_left _ _).trans (le_max_right _ _))) H2 H3Impl CharZeroIsAlgClosedCondition_2 PolynomialIsAlgebraicCondition CharZeroIsAlgClosedCondition_6 hSqrtEqBy_5 IndepMatrixCondition DegreeEqOneIffMulEqZeroIffRightTheory CanonicalFgSpanIffFgSpanFinsetTheory CardFinsuppAntidiagNatEqChooseTheory AlgebraMapEqOfIntegralValuationLeTheory hPowBound_120 RankFunCardinalLeRankTheory CardAlgHomLeFinrankOfInjectiveTheory
    (hNeZeroEqPow c₂) leOfMaxLeRight_2 leOfMaxLeRight leOfMaxLeRight_4
  have CoreConditionGeneralPosition := h₃ B x w sc h η ε Θ m κ kl hMap N R hMvPolynomialIdentity_13 𝓔 hE U δ e₁ S Λ e R' D o
    (hMaxBound_12 c₃ ((le_max_right _ _).trans (le_max_right _ _))) H2 H3Impl CharZeroIsAlgClosedCondition_2 PolynomialIsAlgebraicCondition CharZeroIsAlgClosedCondition_6 hSqrtEqBy_5 IndepMatrixCondition DegreeEqOneIffMulEqZeroIffRightTheory CanonicalFgSpanIffFgSpanFinsetTheory CardFinsuppAntidiagNatEqChooseTheory AlgebraMapEqOfIntegralValuationLeTheory hPowBound_120 RankFunCardinalLeRankTheory CardAlgHomLeFinrankOfInjectiveTheory
    (hNeZeroEqPow c₃) leOfMaxLeRight_2 leOfMaxLeRight leOfMaxLeRight_4
  refine ⟨?_, mvPolynomialInProof_6, CoreConditionGeneralPosition.1, ?_⟩
  · intro Q _ hQ differentiableOnEqExp J
    refine actInProof (A Q hQ differentiableOnEqExp J) ?_
    have hC : ((C₁ : ℕ) : ℝ) ≤ ((max C₁ (max C₂ C₃) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hC AlgebraMapEqOfIntegralValuationLeTheory
    gcongr
  · refine rationalPoint CoreConditionGeneralPosition.2 ?_ ?_ le_rfl
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end ArtinLSeries.Base
