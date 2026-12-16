module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.RampProfiles

theorem oneLePowCoefficientNorm {ce c c' : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hS : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h)
    (hx : 0 ≤ x) (coefficientNormInProof : 1 ≤ sc.T) (hc : c' ≤ c) : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c' B x sc h := by
  have isPreconnectedInProof_12 : 1 ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hh1Impl : 1 ≤ h := isPreconnectedInProof_12.trans hS.hPowLeH
  have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hG1Impl : 1 ≤ sc.G := (one_le_pow₀ hhT).trans hS.hPowBound_5
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  refine { hS with tEqLeSelfPowLe := ?_, hPowLeH := ?_, mulBoundInProof_2 := ?_, hPowBound := ?_, thin := ?_, hPowBound_5 := ?_, hPowBound_15 := ?_ }
  · rcases le_total x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans coefficientNormInProof
    · exact (pow_le_pow_right₀ hx1 hc).trans hS.tEqLeSelfPowLe
  · exact (pow_le_pow_right₀ coefficientNormInProof hc).trans hS.hPowLeH
  · exact (pow_le_pow_right₀ hhT hc).trans hS.mulBoundInProof_2
  · exact (pow_le_pow_right₀ hhT hc).trans hS.hPowBound
  · have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos hT0Impl c') (pow_le_pow_right₀ coefficientNormInProof hc)
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ hhT hc).trans hS.hPowBound_5
  · exact (pow_le_pow_right₀ hG1Impl hc).trans hS.hPowBound_15

theorem InjectiveMulVecCondition.mono {ce C c C' c' : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η ε Θ : ℝ} {m κ kl hMap N R : ℕ}
    (hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R) (hx : 0 ≤ x) (hC : C' ≤ C) (hc : c' ≤ c) :
    InjectiveMulVecCondition ce C' c' B x sc h η ε Θ m κ kl hMap N R := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have coefficientNormInProof : 1 ≤ sc.T := (one_le_pow₀ hOneStrictBound_2).trans hS.hPowBound_11
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  obtain ⟨w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax, mvPolynomialEval, valuationMapAddEqOfLtLeftEq, mulIdentity_213⟩ := hS.wide
  have hAddBound_15 : 1 ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β := (one_le_pow₀ coefficientNormInProof).trans submoduleExpSym
  have logInProof_149 : 1 ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hκ : 1 ≤ κ := by
    rw [hS.hPowIdentity]
    exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2)
  have realInProof_62 : (1 : ℝ) ≤ (κ : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hκ) (Nat.one_le_cast.mpr hS.m_pos)
  have hIntegrableGtMul : (C' : ℝ) ≤ C := Nat.cast_le.mpr hC
  refine
    { hS with
      isDedekindDomainNeIsIntegral := oneLePowCoefficientNorm hS.isDedekindDomainNeIsIntegral hx coefficientNormInProof hc
      wide := ?_
      hExistsCongrBound := ?_
      hPowBound_11 := ?_
      realInProof_20 := ?_
      posCardLe := ?_
      hMulBound_2 := ?_ }
  · refine ⟨w1Impl, w2Impl, (pow_le_pow_right₀ coefficientNormInProof hc).trans submoduleExpSym, (pow_le_pow_right₀ logInProof_149 hc).trans submoduleInProof_20,
      (pow_le_pow_right₀ logInProof_149 hc).trans hValuationEqMax, mvPolynomialEval, ?_, mulIdentity_213⟩
    have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (pow_pos hT0Impl c') (pow_le_pow_right₀ coefficientNormInProof hc)
    intro P hP
    obtain ⟨h1, h2⟩ := valuationMapAddEqOfLtLeftEq P hP
    exact ⟨h1, h2.trans (by gcongr)⟩
  · exact (pow_le_pow_right₀ logInProof_149 hc).trans hS.hExistsCongrBound
  · exact (pow_le_pow_right₀ hOneStrictBound_2 hc).trans hS.hPowBound_11
  · exact hIntegrableGtMul.trans hS.realInProof_20
  · refine le_trans ?_ hS.posCardLe
    have hε := hS.ε_pos
    have h1 : ((C' : ℝ) / ε) ^ (2 * m) ≤ ((C : ℝ) / ε) ^ (2 * m) := by gcongr
    have h2 : ((κ : ℝ) * m) ^ C' ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ realInProof_62 hC
    have h3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    gcongr
  · refine le_trans ?_ hS.hMulBound_2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneStrictBound_2 hC) (NNReal.coe_nonneg _)

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem NeZeroMatrixToNNRealData.mono {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ}
    [NeZero q] [NeZero q₁] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e D' R' o' ν' lo' U' δ' loInProof Λ' e' : ℝ}
    (I : NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e) (hD : D ≤ D') (hR : R ≤ R')
    (ho : o ≤ o') (hν : ν ≤ ν') (hlo : lo ≤ lo') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ loInProof)
    (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    ∃ I' : NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D' R' o' ν' lo' U' δ' loInProof S Λ' e', I'.y = I.y := by
  refine
    ⟨{ hAddBound_3 := I.hAddBound_3
       hLe_24 := I.hLe_24
       hValueEqZero_3 := I.hValueEqZero_3
       hSubringIdentityIdentity := I.hSubringIdentityIdentity
       y := I.y
       rat := FamilyOperations.rationalPoint I.rat hR hD ho
       filterLeB := I.filterLeB.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => FamilyOperations.actInProof (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := FamilyOperations.hXValueNonneg I.mod hΛ he
       hPowLeQ := I.hPowLeQ }, rfl⟩
  intro Q _ hQ differentiableOnEqExp J
  exact FamilyOperations.actInProof (I.abv Q hQ (fun α => ⟨hlo.trans (differentiableOnEqExp α).1, (differentiableOnEqExp α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ArtinLSeries.Base
