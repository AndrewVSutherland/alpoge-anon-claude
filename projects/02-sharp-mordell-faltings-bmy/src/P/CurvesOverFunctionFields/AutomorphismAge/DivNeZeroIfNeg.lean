import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace AdjoinAlgHomExtFinrankSpanTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

theorem degreeBoundInProof_3 (D : EqnLocallyOpensToBaseData L K) (h : ∀ Q, 0 ≤ D Q) (P : PlaceImpl L K) : D P ≤ D.asIdealEqP := by
  classical
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem oneIdentity_484 (σ : K ≃ₐ[L] K) (x : K) (hx : IntermediateField.adjoin L {x} = ⊤) (h : σ x = x) : σ = 1 := by
  have key : (σ : K →ₐ[L] K).comp (IntermediateField.adjoin L ({x} : Set K)).val =
      (IntermediateField.adjoin L ({x} : Set K)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    have hy' : y = x := Set.mem_singleton_iff.1 hy
    subst hy'
    simpa using h
  ext a
  have ha : a ∈ IntermediateField.adjoin L {x} := by rw [hx]; trivial
  have := DFunLike.congr_fun key ⟨a, ha⟩
  rw [AlgEquiv.one_apply]
  simpa using this

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem subringLeCard (hC : CardInjectiveSupportMonomialPrimes) (toBlocksInProof_3 : ClosedAppSubAppData) (X : Frame L K) (P Q : PlaceImpl L K) (x : K)
    (hxP : P.valuationIdentity x = 1) (hxQ : Q.valuationIdentity x = -1) (hxR : ∀ R : PlaceImpl L K, R ≠ P → R ≠ Q → R.valuationIdentity x = 0)
    (hgen : IntermediateField.adjoin L {x} = ⊤) (φ : K ≃ₐ[L] K) :
    (arithmeticActionImpl φ P = P → arithmeticActionImpl φ Q = Q → aevalIdentity_12 φ P * aevalIdentity_12 φ Q = 1) ∧ (arithmeticActionImpl φ P = Q → arithmeticActionImpl φ Q = P → φ ^ 2 = 1) := by
  obtain ⟨-, -, hA⟩ := toBlocksInProof_3 L K X
  have hbij := (hA φ φ).2.2.2.1
  have htrImpl := (hA φ φ).2.2.2.2.1
  have hM := hC.unfoldVAdd
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuationEqWithZero] at hxP
    exact absurd hxP (by norm_num)
  have hMapNeZeroIffDistinct_6 : φ x ≠ 0 := inj φ x hx0
  constructor
  · intro hP hQ
    have hordImpl : ∀ R : PlaceImpl L K, R.valuationIdentity (φ x / x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [(arithmeticActionImpl φ R').valuationIdentityIdentity_2 hM hMapNeZeroIffDistinct_6 hx0, (htrImpl R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, sub_self]
      by_cases h2 : R' = Q
      · rw [h2, hQ, sub_self]
      have hne1 : arithmeticActionImpl φ R' ≠ P := fun h => h1 (hbij.1 (h.trans hP.symm))
      have hne2 : arithmeticActionImpl φ R' ≠ Q := fun h => h2 (hbij.1 (h.trans hQ.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2, sub_self]
    obtain ⟨c, hc⟩ := hC.ratFunc_15 L K _ (fun R => Or.inr (hordImpl R).ge)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact div_ne_zero hMapNeZeroIffDistinct_6 hx0 hc
    have mvPolynomialInProof_37 := (((hA φ φ).2.2.2.2.2.2 P hP).1 x hx0).2
    have hValuationLtOne_3 := (((hA φ φ).2.2.2.2.2.2 Q hQ).1 x hx0).2
    rw [hc, P.algebraMapEqC hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, hxP, zpow_one] at mvPolynomialInProof_37
    rw [hc, Q.algebraMapEqC hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, hxQ, zpow_neg_one] at hValuationLtOne_3
    have hLeTransIdentity_23 : aevalIdentity_12 φ Q ≠ 0 := by
      intro h
      rw [h, inv_zero] at hValuationLtOne_3
      exact hc0 hValuationLtOne_3
    rw [← mvPolynomialInProof_37, hValuationLtOne_3, inv_mul_cancel₀ hLeTransIdentity_23]
  · intro hP hQ
    have hordImpl : ∀ R : PlaceImpl L K, R.valuationIdentity (φ x * x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [hM L K _ _ _ hMapNeZeroIffDistinct_6 hx0, (htrImpl R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, hxP, hxQ]; norm_num
      by_cases h2 : R' = Q
      · rw [h2, hQ, hxP, hxQ]; norm_num
      have hne1 : arithmeticActionImpl φ R' ≠ P := fun h => h2 (hbij.1 (h.trans hQ.symm))
      have hne2 : arithmeticActionImpl φ R' ≠ Q := fun h => h1 (hbij.1 (h.trans hP.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2]
      norm_num
    obtain ⟨c, hc⟩ := hC.ratFunc_15 L K _ (fun R => Or.inr (hordImpl R).ge)
    have hc0 : algebraMap L K c ≠ 0 := by rw [← hc]; exact mul_ne_zero hMapNeZeroIffDistinct_6 hx0
    have hφ : φ x = algebraMap L K c / x := eq_div_of_mul_eq hx0 hc
    have h2 : (φ ^ 2) x = x := by
      rw [pow_two, AlgEquiv.mul_apply, hφ, map_div₀, AlgEquiv.commutes, hφ]
      field_simp
    exact oneIdentity_484 (φ ^ 2) x hgen h2

theorem aevalIff_4 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame L K) (P Q : PlaceImpl L K) (x : K)
    (hxP : P.valuationIdentity x = 1) (hxQ : Q.valuationIdentity x = -1) (hxR : ∀ R : PlaceImpl L K, R ≠ P → R ≠ Q → R.valuationIdentity x = 0)
    (R : PlaceImpl L K) (hRNeP : R ≠ P) (extInProof_16 : R ≠ Q) : X.K R = -R.valuationIdentity (X.D x) := by
  have hM := hC.unfoldVAdd
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuationEqWithZero] at hxP
    exact absurd hxP (by norm_num)
  have hSubalgebraEqLeTrans_7 : ∀ R' : PlaceImpl L K, R' ≠ Q → R'.oneLeFinrank 0 x := by
    intro R' hR'
    right
    by_cases h : R' = P
    · rw [h, hxP]; norm_num
    · rw [hxR R' h hR']
  obtain ⟨t, ht⟩ : ∃ t, t = x - algebraMap L K (R.val x) := ⟨_, rfl⟩
  have ht1Impl : R.oneLeFinrank 1 t := by rw [ht]; exact R.algebraMapInProof_8 hC.ratFunc_2 (hSubalgebraEqLeTrans_7 R extInProof_16)
  have ht0Impl : t ≠ 0 := by
    intro h
    rw [ht, sub_eq_zero] at h
    by_cases hc : R.val x = 0
    · rw [hc, map_zero] at h; exact hx0 h
    · rw [h, hC.ratFunc L K P _ hc] at hxP; exact absurd hxP (by norm_num)
  have hPlace_2 : ∀ R' : PlaceImpl L K, R' ≠ Q → R'.oneLeFinrank 0 t := fun R' h => by
    rw [ht]; exact R'.subEqAddNeg hM hC.addValuationWithTop (hSubalgebraEqLeTrans_7 R' h) (R'.algebraMapInProof_4 hC.ratFunc _)
  have hQMembership : Q.oneLeFinrank (-1) t := by
    rw [ht]
    exact Q.subEqAddNeg hM hC.addValuationWithTop (Or.inr (le_of_eq hxQ.symm)) (Q.leTransInProof (by norm_num) (Q.algebraMapInProof_4 hC.ratFunc _))
  have hD0 : ∀ R', 0 ≤ (evalLePow L t + Finsupp.single Q 1 : EqnLocallyOpensToBaseData L K) R' := by
    intro R'
    rw [Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 ht0Impl, Finsupp.single_apply]
    by_cases h : R' = Q
    · rw [if_pos h.symm, h]
      have := (Q.valuationIdentityIff ht0Impl).1 hQMembership
      omega
    · rw [if_neg (Ne.symm h)]
      have := (R'.valuationIdentityIff ht0Impl).1 (hPlace_2 R' h)
      omega
  have hs1 : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single Q (1 : ℤ) : EqnLocallyOpensToBaseData L K) = 1 := by simp [EqnLocallyOpensToBaseData.asIdealEqP]
  have hle := degreeBoundInProof_3 _ hD0 R
  rw [EqnLocallyOpensToBaseData.mLeAdd, hC.arithmeticCondition_2 L K t ht0Impl, zero_add, hs1, Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 ht0Impl,
    Finsupp.single_apply, if_neg (Ne.symm extInProof_16)] at hle
  have hto : R.valuationIdentity t = 1 := by
    have := (R.valuationIdentityIff ht0Impl).1 ht1Impl
    omega
  have hDt : X.D t = X.D x := by rw [ht, map_sub, X.D.map_algebraMap, sub_zero]
  rw [hC.ratFunc_9 L K X R t hto, hDt]

theorem lieSubalgebraLeCard (hC : CardInjectiveSupportMonomialPrimes) (X : Frame L K) (P Q : PlaceImpl L K) (hg : genusImpl L K = 0) (hPQ : P ≠ Q) (x : K)
    (hxP : P.valuationIdentity x = 1) (hxQ : Q.valuationIdentity x = -1) (hxR : ∀ R : PlaceImpl L K, R ≠ P → R ≠ Q → R.valuationIdentity x = 0) :
    ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) = 1 ∧
      Q.val (y * (Q.aevalIff_4 / X.D Q.aevalIff_4) ^ 2) = 1 := by
  have hM := hC.unfoldVAdd
  have hI := hC.placeCondition
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuationEqWithZero] at hxP
    exact absurd hxP (by norm_num)
  obtain ⟨hDx, hKP⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hxP
  have hxi : Q.valuationIdentity x⁻¹ = 1 := by rw [Q.orderIdentity hM hx0, hxQ]; norm_num
  obtain ⟨hRatFuncFrameCondition, hRatFuncFrameCondition_3⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 Q hxi
  have hlb : X.D x⁻¹ * x = -(x⁻¹ * X.D x) := by
    have h := X.D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx0, X.D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h.symm
  have hKQ : X.K Q = -(Q.valuationIdentity (X.D x)) - 2 := by
    have := congrArg Q.valuationIdentity hlb
    rw [hM L K Q _ _ hRatFuncFrameCondition hx0, Q.valuationIdentityIdentity_6 hM, hM L K Q _ _ (inv_ne_zero hx0) hDx, Q.orderIdentity hM hx0, hxQ] at this
    rw [hRatFuncFrameCondition_3]
    linarith
  have hy0 : (X.D x / x) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hDx hx0)
  have hyo : ∀ R : PlaceImpl L K, R.valuationIdentity ((X.D x / x) ^ 2) = 2 * (R.valuationIdentity (X.D x) - R.valuationIdentity x) := by
    intro R
    rw [R.orderIdentity_3 hM (div_ne_zero hDx hx0), R.valuationIdentityIdentity_2 hM hDx hx0]
    push_cast
    ring
  have hymemImpl : (X.D x / x) ^ 2 ∈ X.R 2 (.single P 2 + .single Q 2) := by
    show _ ∈ pImpl L _
    rw [hI]
    intro R
    rw [R.valuationIdentityIff hy0, hyo]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : R = P
    · rw [h1, if_pos rfl, if_neg (Ne.symm hPQ), hxP, hKP]
      omega
    by_cases h2 : R = Q
    · rw [h2, if_pos rfl, if_neg hPQ, hxQ, hKQ]
      omega
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), hxR R h1 h2, aevalIff_4 hC X P Q x hxP hxQ hxR R h1 h2]
    omega
  have hs : ∀ R : PlaceImpl L K, EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single R (2 : ℤ) : EqnLocallyOpensToBaseData L K) = 2 :=
    fun R => by simp [EqnLocallyOpensToBaseData.asIdealEqP]
  have hdegImpl : ((2 : ℤ) • X.K + (Finsupp.single P 2 + Finsupp.single Q 2)).asIdealEqP = 0 := by
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7 L K X, hs, hs, hg]
    norm_num
  have hdim := hC.finrankCondition L K _ (le_of_eq hdegImpl.symm)
  rw [hdegImpl] at hdim
  have hdim' : (finrank L ↥(X.R 2 (.single P 2 + .single Q 2)) : ℤ) ≤ 0 + 1 := hdim
  have hfin : FiniteDimensional L (X.R 2 (.single P 2 + .single Q 2)) := hC.ratFunc_5 L K _
  have heq : L ∙ (X.D x / x) ^ 2 = X.R 2 (.single P 2 + .single Q 2) := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hymemImpl)
    rw [finrank_span_singleton hy0]
    omega
  refine ⟨_, heq.symm, ?_, ?_⟩
  · have hz := P.evalIdentity_6 hC.ratFunc_3
    have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
    obtain ⟨hDz, hValuationIdentity_8⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
    have hMetricIdentity := hC.ratFunc_27 L K X P x hx0
    rw [hxP, Int.cast_one] at hMetricIdentity
    have hgeImpl : P.oneLeFinrank (-(X.K P) - 1) (X.D x / x) := by
      rw [P.valuationIdentityIff (div_ne_zero hDx hx0), P.valuationIdentityIdentity_2 hM hDx hx0, hxP, hKP]
      omega
    have hrestrict := hC.ratFunc_18 L K X P P.aevalIff_4 _ hz hgeImpl
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * P.aevalIff_4 / X.D P.aevalIff_4 := ⟨_, rfl⟩
    have hvs : P.val s = 1 := by rw [hs, ← hrestrict, hMetricIdentity]
    have heightOneSpectrum_6 : P.valuationIdentity s = 0 := by
      rw [hs, P.valuationIdentityIdentity_2 hM (mul_ne_zero (div_ne_zero hDx hx0) hz0Impl) hDz,
        hM L K P _ _ (div_ne_zero hDx hx0) hz0Impl, P.valuationIdentityIdentity_2 hM hDx hx0, hxP, hz]
      linarith [hKP, hValuationIdentity_8]
    have hidImpl : (X.D x / x) ^ 2 * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [hidImpl, P.valuationEqUnder hC (Or.inr heightOneSpectrum_6.ge), hvs, one_pow]
  · have hz := Q.evalIdentity_6 hC.ratFunc_3
    have hz0Impl := Q.aevalIffNeZero hC.ratFunc_3
    obtain ⟨hDz, hValuationIdentity_8⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 Q hz
    have hMetricIdentity := hC.ratFunc_27 L K X Q x hx0
    rw [hxQ] at hMetricIdentity
    have hgeImpl : Q.oneLeFinrank (-(X.K Q) - 1) (X.D x / x) := by
      rw [Q.valuationIdentityIff (div_ne_zero hDx hx0), Q.valuationIdentityIdentity_2 hM hDx hx0, hxQ, hKQ]
      omega
    have hrestrict := hC.ratFunc_18 L K X Q Q.aevalIff_4 _ hz hgeImpl
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * Q.aevalIff_4 / X.D Q.aevalIff_4 := ⟨_, rfl⟩
    have hvs : Q.val s = -1 := by
      rw [hs, ← hrestrict, hMetricIdentity]
      push_cast
      ring
    have heightOneSpectrum_6 : Q.valuationIdentity s = 0 := by
      rw [hs, Q.valuationIdentityIdentity_2 hM (mul_ne_zero (div_ne_zero hDx hx0) hz0Impl) hDz,
        hM L K Q _ _ (div_ne_zero hDx hx0) hz0Impl, Q.valuationIdentityIdentity_2 hM hDx hx0, hxQ, hz]
      linarith [hKQ, hValuationIdentity_8]
    have hidImpl : (X.D x / x) ^ 2 * (Q.aevalIff_4 / X.D Q.aevalIff_4) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [hidImpl, Q.valuationEqUnder hC (Or.inr heightOneSpectrum_6.ge), hvs]
    norm_num

end AdjoinAlgHomExtFinrankSpanTheory

theorem ratFunc_59 : SchemeSettingCondition := by
  intro hC toBlocksInProof_3 L K _ _ _ _ X P Q hg hPQ
  obtain ⟨x, hxP, hxQ, hxR, hgen⟩ := hC.ratFunc_48 L K P Q hg hPQ
  exact ⟨fun φ => AdjoinAlgHomExtFinrankSpanTheory.subringLeCard hC toBlocksInProof_3 X P Q x hxP hxQ hxR hgen φ,
    AdjoinAlgHomExtFinrankSpanTheory.lieSubalgebraLeCard hC X P Q hg hPQ x hxP hxQ hxR⟩

end Arithmetic.FunctionFieldCurves.AutomorphismAge
