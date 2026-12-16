module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.OrderReduction.SqrtMulIdentity
public import P.ResidueBoxFamilies.RampProfiles.FamLeCard
public import P.ResidueBoxFamilies.ProductApproximation.MonicIffSum
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem ofApplyGtFam_3 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ ζ ζ' : ∀ α, NeZeroFamZModCellData w sc (q α) (ofApply h η P α),
      CondSuccCondition (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨naturalInProof_34, C₀, hS⟩ := uLeLog hH
  refine ⟨naturalInProof_34, C₀, 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hS ce hce
  refine ⟨max c₁ 6000, ?_⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq ζ ζ'
  have hΘ : 100 ≤ Θ := s.step.ge
  have hPowBound_3 : Θ ^ 6000 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith) (le_max_right c₁ 6000)).trans s.step.pow_le
  have hsup := (hc₁ (w := w) (U := sc.T / 4) hx (MetricSpaceCountablePolynomialDep.mono hx (le_max_left _ _) le_rfl le_rfl s) hm le_rfl).1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT : (0 : ℝ) < sc.T := by linarith
  have powNeZero : ∀ α, CondSuccCondition (ζ α).toFamImpl (ζ' α).toFamImpl (2 / sc.T) := by
    intro α
    have hb : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
      have := s.step.oneLeMulOfOneLeOfOneLe
      linarith
    obtain ⟨Q, hAevalGtElim, hQq, hPosOfNeZeroIdentity, hLogLePow_11, mvPowerSeriesPderiv_2⟩ :=
      BoxOneLeSqrtTheory.monicIffSum hΘ hPowBound_3 hb (q α) (NeZero.pos (q α)) (hq α)
    haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
    obtain ⟨J⟩ := (hsup (P α) (hP α)).1 Q hPosOfNeZeroIdentity mvPowerSeriesPderiv_2
    exact ResidueFamilyEstimates.coefficientNormLeTrans hQq hLogLePow_11 J (ζ α) (ζ' α)
  have h2 : 2 / sc.T ≤ η := by
    have hη := s.step.subringMembershipIdentity
    have hTBound_3 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hPowBound_3
    have h1 : 1 ≤ η * Θ := by
      have h := mul_le_mul_of_nonneg_left s.step.eta hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at h
    rw [div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left hTBound_3 hη.le, mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Θ)]
  intro X hX
  refine (CondSuccCondition.productSubmodules powNeZero X hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

theorem ofApplyGtFam_2 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η P α)) (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (ofApply h η P α)),
      CondSuccCondition (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨naturalInProof_34, C₀, C, hC, H⟩ := ofApplyGtFam_3 hH
  obtain ⟨hScIdentity_24, H₁⟩ := powBoundInProof_55 0
  refine ⟨max naturalInProof_34 hScIdentity_24, C₀, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc⟩ := H ce (le_of_max_le_left hce)
  obtain ⟨c₂, hc₂⟩ := H₁ ce (le_of_max_le_right hce)
  refine ⟨max (max c c₂) 6000, ?_⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq J ζ
  have hT := (hc₂ hx (MetricSpaceCountablePolynomialDep.mono hx (le_trans (le_max_right c c₂) (le_max_left _ _)) (Nat.zero_le _) le_rfl s)).1
  have hΘ : 100 ≤ Θ := s.step.ge
  have hPowBound_3 : Θ ^ 6000 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (le_max_right _ _)).trans s.step.pow_le
  have hAddLeFoldl := (BoxOneLeSqrtTheory.logBound_104 hΘ hPowBound_3).1
  have hcell : ∀ α, ∃ isOfFinOrderInProof_8 : NeZeroFamZModCellData w sc (q α) (ofApply h η P α), isOfFinOrderInProof_8.toFamImpl = (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    intro α
    obtain ⟨isOfFinOrderInProof_8, h₀, _⟩ := ResidueFamilyEstimates.existsOneDivInvAnti hT ((hq α).trans hAddLeFoldl) (J α)
    exact ⟨isOfFinOrderInProof_8, h₀⟩
  choose isOfFinOrderInProof_8 isPrimitiveRoot_16 using hcell
  have key := hc hx (MetricSpaceCountablePolynomialDep.mono hx (le_trans (le_max_left c c₂) (le_max_left _ _)) le_rfl le_rfl s) hm hP hq isOfFinOrderInProof_8 ζ
  simpa only [isPrimitiveRoot_16] using key

theorem mvPolynomialNonneg_2 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε, submoduleInProof_46 s.y ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ P m q _ D R o ε hx s hm hP hq ho hOLePow hε st
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.isDedekindDomainNeIsIntegral.hPowLeH)
  have hη := s.step.subringMembershipIdentity
  have hOneBound_22 : η ≤ 1 / 50 := s.step.arithmeticPos.trans (by norm_num)
  have hR : 0 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by positivity
  by_cases hU : ∃ X : MixedSampleSpace → Box q, IsUniformLocal X
  · obtain ⟨X, hX⟩ := hU
    rw [submoduleIdentity_5 _ X hX]
    have hBc := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
    have prodApply : ∀ α, (st.ζ α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
      fun α => ⟨(st.ζ α).fix _ (hBc.1 α), (st.ζ α).mean _ (hBc.1 α)⟩
    have P' : radius ((FamImpl.productSubmodules fun α => (st.ζ α).toFamImpl).Y X) ^ 2 = ∑ α, radius ((st.ζ α).Y fun o => X o α) ^ 2 := by
      rw [← matrixEqPow]
      simp only [← matrixEqPow]
      exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 hBc.2 prodApply prodApply
    have coefficientNormInProof : 1 / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hT
    have powNeZero : ∀ α, radius ((st.ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
      intro α
      have e1 := (abs_le.1 ((st.good α).powEqFinrank _ (hBc.1 α))).2
      have e2 := RampProfiles.CeilToNatSelfLeToNatTheory.rangeIoiLeM (n := sc.n) hh hη hOneBound_22 hm (hP α)
      linarith
    have hpi : radius ((FamImpl.productSubmodules fun α => (st.ζ α).toFamImpl).Y X) ^ 2 ≤ ((m : ℝ) + 1) * Fintype.card σ := by
      rw [P']
      calc ∑ α, radius ((st.ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
            Finset.sum_le_sum fun α _ => powNeZero α
        _ = ((m : ℝ) + 1) * Fintype.card σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hsq : radius ((FamImpl.productSubmodules fun α => (st.ζ α).toFamImpl).Y X) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card σ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpi)
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt sc.n + 1 := by
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc.n)
      have hn0Impl := Real.sqrt_nonneg (sc.n : ℝ)
      have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((Real.sqrt sc.n + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt sc.n + 1 := Real.sqrt_sq (by positivity)
    have hd := st.isOpenMemTarget X hX
    have htriImpl : radius (st.y.Y X) ≤ dist (st.y.Y X) ((FamImpl.productSubmodules fun α => (st.ζ α).toFamImpl).Y X) +
        radius ((FamImpl.productSubmodules fun α => (st.ζ α).toFamImpl).Y X) := dist_triangle _ _ _
    have hs0 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hs0]
  · unfold submoduleInProof_46
    rw [dif_neg hU]
    exact hR

theorem logLeM_3 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {m : ℕ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    ∀ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α) ≤ m := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ P m hx s hm hP α
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.isDedekindDomainNeIsIntegral.hPowLeH)
  exact RampProfiles.CeilToNatSelfLeToNatTheory.rangeIoiLeM hh s.step.subringMembershipIdentity (s.step.arithmeticPos.trans (by norm_num)) hm (hP α)

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
