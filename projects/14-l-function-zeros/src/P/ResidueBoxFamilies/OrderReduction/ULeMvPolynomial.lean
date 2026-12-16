module

public import P.ResidueBoxFamilies.RampProfiles.PowLeThin
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.RampProfiles.QLePow
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.FamZMod
public import P.ResidueBoxFamilies.ProductApproximation.ULeMvPolynomial
public import P.ResidueBoxFamilies.OrderReduction.DistLeSqrt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ToExtBigOperatorsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

theorem uLeMvPolynomial_3 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → MatrixInProof) (U : ℝ),
    NEqSqrtTheory.MatrixNEqStepPowLeData ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : mvPolynomialInProof_2 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (P α).of_applyInProof h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ y : FamImpl w (∀ k : τ × Fin N, ZMod (2 ^ e)),
      RationalPointInProof y (Θ ^ 5 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.AtTopMeasureCondition sc (2 ^ e) ((P α).of_applyInProof h η)) (X : MixedSampleSpace → ∀ k : τ × Fin N, ZMod (2 ^ e)), IsUniformLocal X →
        dist (y.Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤
          (ε + ResidueFamilyEstimates.oneInProof sc 6) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun k : τ × Fin N => (P k.1).of_applyInProof h η) y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + ResidueFamilyEstimates.oneInProof sc 6) := by
  obtain ⟨hScIdentity_24, H₁⟩ := HsSTheory.uLeMvPolynomial hH
  obtain ⟨hPowBound_159, H₂⟩ := NEqSqrtTheory.qLePow hH 0
  obtain ⟨hArtinLSeriesLog, H₃⟩ := NEqSqrtTheory.artinLSeriesGtOfApply 0
  refine ⟨max hScIdentity_24 (max hPowBound_159 hArtinLSeriesLog), fun ce hce => ?_⟩
  obtain ⟨c₁, H₁'⟩ := H₁ ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, H₂'⟩ := H₂ ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hLeTransLeMaxRight_3⟩ := H₃ ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max c₁ (max c₂ c₃), fun c hc => ?_⟩
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 transcendentalZMod hR0Impl hRBound_2 hONonneg_2 hOLePow hε0 hSubMemPow hValueNonneg hU s hAlgebraMapIffValuation
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have listHeightLog : 0 < h := lt_of_lt_of_le (pow_pos hT0Impl _) hN.isDedekindDomainNeIsIntegral.hPowLeH
  obtain ⟨subfieldIdentity_2, -⟩ := hLeTransLeMaxRight_3 c (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ
    M N e P (fun _ => e) U listHeightLog hN.step.subringMembershipIdentity (by linarith [hN.step.arithmeticPos]) hN
  obtain ⟨-, -, -, hfQImpl, hPowEqOneLePow_5, hPowIdentity_29, -⟩ :=
    H₂' c (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ M N e P (fun _ => e) U hN
  obtain ⟨s', hLeTransLeMaxLeft_4, hLeTransLeMaxLeft_3⟩ := H₁' c (le_trans (le_max_left _ _) hc) Θ B x w sc h η n m τ M N e P U hN hD0 transcendentalZMod hR0Impl
    hRBound_2 hONonneg_2 hOLePow hε0 hSubMemPow hValueNonneg hU s hAlgebraMapIffValuation
  have hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.AtTopMeasureCondition sc Q ((P α).of_applyInProof h η)) := fun α =>
    ⟨2 ^ (e + 2 * sc.n), inferInstance, (hPowEqOneLePow_5 α).1, (hPowEqOneLePow_5 α).2.2.2,
      hfQImpl α (2 ^ (e + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hByIdentity_154 : 2 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    unfold ResidueFamilyEstimates.oneInProof
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have h2 : 2 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hT0Impl.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hT0Impl]
      have hs : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hT0Impl.le
      have hValueNeZero_23 : 10 ≤ Real.sqrt sc.T := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sc.tEqLeSelfPowLe])
      have hSqrtPosIdentity : 0 < Real.sqrt sc.T := by linarith
      have hsTImpl : (Real.sqrt sc.T)⁻¹ * sc.T = Real.sqrt sc.T := by
        rw [inv_mul_eq_div, div_eq_iff hSqrtPosIdentity.ne']
        exact hs.symm
      rw [hsTImpl]
      linarith
    linarith
  have hByIdentity_639 : o₁ sc ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  refine ⟨ActProdCommTheory.famZMod_9 N s.y, ?_, fun J X hX => ?_, ?_⟩
  · have := rationalPointComapSubmodule (FamilyOperations.uniqueApplySymmApply (ActProdCommTheory.zMod_111 N τ (2 ^ e))) s'.rat
    rw [hLeTransLeMaxLeft_4] at this
    exact this
  · refine (SqrtMulSqrtMulTheory.distLeSqrt_9 subfieldIdentity_2 N s hε0 (hPowIdentity_29 (Classical.arbitrary τ)) hQ J X hX).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have := ActProdCommTheory.comapSubmoduleGt_5 (p := fun α => (P α).of_applyInProof h η) hLeTransLeMaxLeft_3
    rw [hLeTransLeMaxLeft_4] at this
    exact artinLSeriesAct le_rfl (by linarith) this

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ToExtBigOperatorsTheory
