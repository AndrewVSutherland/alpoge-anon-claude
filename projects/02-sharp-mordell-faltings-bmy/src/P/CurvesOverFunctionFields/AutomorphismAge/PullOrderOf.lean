import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace MinimalPeriodDvdMinimalPeriodPosTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

theorem arithmeticActionIff_9 (φ : K ≃ₐ[L] K) (P : PlaceImpl L K) (x : K) : x ∈ (arithmeticActionImpl φ P).R ↔ φ.symm x ∈ P.R := Iff.rfl

theorem arithmeticActionIdentity (φ ψ : K ≃ₐ[L] K) (P : PlaceImpl L K) : arithmeticActionImpl (φ * ψ) P = arithmeticActionImpl φ (arithmeticActionImpl ψ P) := by
  apply PlaceImpl.pEqQ
  ext x
  rw [arithmeticActionIff_9, arithmeticActionIff_9, arithmeticActionIff_9]
  have : (φ * ψ).symm x = ψ.symm (φ.symm x) := by
    apply (φ * ψ).injective
    simp [AlgEquiv.mul_apply]
  rw [this]

theorem arithmeticActionEqEval (P : PlaceImpl L K) : arithmeticActionImpl 1 P = P := by
  apply PlaceImpl.pEqQ
  ext x
  rw [arithmeticActionIff_9]
  have : (1 : K ≃ₐ[L] K).symm x = x := by
    apply (1 : K ≃ₐ[L] K).injective
    simp
  rw [this]

theorem arithmeticActionIdentity_30 (φ : K ≃ₐ[L] K) (n : ℕ) : arithmeticActionImpl (φ ^ n) = (arithmeticActionImpl φ)^[n] := by
  induction n with
  | zero => funext P; simp only [pow_zero, Function.iterate_zero, id_eq]; exact arithmeticActionEqEval P
  | succ n ih => funext P; rw [pow_succ, arithmeticActionIdentity, ih, Function.iterate_succ_apply]

theorem bijectiveGtSmoothCurve (φ : K ≃ₐ[L] K) : Function.Bijective (arithmeticActionImpl φ) :=
  Function.bijective_iff_has_inverse.2 ⟨arithmeticActionImpl φ⁻¹, fun P => by rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval],
    fun P => by rw [← arithmeticActionIdentity, mul_inv_cancel, arithmeticActionEqEval]⟩

theorem orderOfPos (φ : K ≃ₐ[L] K) (hφ : IsOfFinOrder φ) (P : PlaceImpl L K) :
    0 < mapsToIdentity φ P ∧ mapsToIdentity φ P ∣ orderOf φ := by
  have hp : Function.IsPeriodicPt (arithmeticActionImpl φ) (orderOf φ) P := by
    show (arithmeticActionImpl φ)^[orderOf φ] P = P
    rw [← arithmeticActionIdentity_30, pow_orderOf_eq_one, arithmeticActionEqEval]
  exact ⟨hp.minimalPeriod_pos hφ.orderOf_pos, hp.minimalPeriod_dvd⟩

theorem pullEqPow (X : Frame L K) (φ : K ≃ₐ[L] K) (q : K) : pull X φ q = φ q * X.D (φ X.x) ^ 2 := rfl

theorem pullIdentity_16 (X : Frame L K) : pull X 1 = 1 := by
  apply LinearMap.ext; intro f
  rw [pullEqPow, AlgEquiv.one_apply, AlgEquiv.one_apply, X.hD, one_pow, mul_one, Module.End.one_apply]

theorem pullIdentity_18 (arithmeticSubmoduleMatrix_87 : SupportMonomialCondition) (X : Frame L K) (φ ψ : K ≃ₐ[L] K) :
    pull X (φ * ψ) = pull X φ * pull X ψ := by
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, pullEqPow, pullEqPow, pullEqPow, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, map_pow, (arithmeticSubmoduleMatrix_87 L K K X X φ).2.1 (ψ X.x)]
  ring

theorem pullIdentity_29 (arithmeticSubmoduleMatrix_87 : SupportMonomialCondition) (X : Frame L K) (φ : K ≃ₐ[L] K) (n : ℕ) : pull X (φ ^ n) = pull X φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact pullIdentity_16 X
  | succ n ih => rw [pow_succ, pow_succ, pullIdentity_18 arithmeticSubmoduleMatrix_87, ih]

theorem algebraicIndependentEqZero (hC : CardInjectiveSupportMonomialPrimes) (φ : K ≃ₐ[L] K) (P : PlaceImpl L K) (f : K) :
    (arithmeticActionImpl φ P).valuationIdentity (φ f) = P.valuationIdentity f ∧ (arithmeticActionImpl φ P).val (φ f) = P.val f :=
  hC.ratFunc_12 L K K ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem aevalEqU (hC : CardInjectiveSupportMonomialPrimes) (φ : K ≃ₐ[L] K) (P : PlaceImpl L K) (h : arithmeticActionImpl φ P = P) (f : K) :
    P.valuationIdentity (φ f) = P.valuationIdentity f ∧ P.val (φ f) = P.val f := by
  have := algebraicIndependentEqZero hC φ P f
  rw [h] at this
  exact this

theorem aevalIdentityEqOne_5 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) : aevalIdentity_12 1 P = 1 := by
  unfold aevalIdentity_12
  rw [AlgEquiv.one_apply, div_self (P.aevalIffNeZero hC.ratFunc_3), P.valuationEqOne hC]

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem cartanMatrixIdentity (hC : CardInjectiveSupportMonomialPrimes) (φ : K ≃ₐ[L] K) (P : PlaceImpl L K) (h : arithmeticActionImpl φ P = P) (f : K) (hf : f ≠ 0) :
    P.valuationIdentity (φ f / f) = 0 ∧ P.val (φ f / f) = aevalIdentity_12 φ P ^ P.valuationIdentity f := by
  have hM := hC.unfoldVAdd
  refine ⟨by rw [P.valuationIdentityIdentity_2 hM (inj φ f hf) hf, (aevalEqU hC φ P h f).1, sub_self], ?_⟩
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
  obtain ⟨m, hm⟩ : ∃ m, m = P.valuationIdentity f := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = f * P.aevalIff_4 ^ (-m) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hf (zpow_ne_zero _ hz0Impl)
  have onePosFinrank : P.valuationIdentity u = 0 := by
    rw [hu, hM L K P _ _ hf (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity hM hz0Impl, hz, hm]; ring
  have hfu : f = u * P.aevalIff_4 ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ hz0Impl, neg_add_cancel, zpow_zero, mul_one]
  have expInProof_152 := inj φ _ hz0Impl
  have hs0 : φ P.aevalIff_4 / P.aevalIff_4 ≠ 0 := div_ne_zero expInProof_152 hz0Impl
  have ha : P.valuationIdentity (φ P.aevalIff_4 / P.aevalIff_4) = 0 := by
    rw [P.valuationIdentityIdentity_2 hM expInProof_152 hz0Impl, (aevalEqU hC φ P h _).1, sub_self]
  have hb : P.valuationIdentity (φ u / u) = 0 := by rw [P.valuationIdentityIdentity_2 hM (inj φ _ hu0) hu0, (aevalEqU hC φ P h _).1, sub_self]
  have hidImpl : φ f / f = φ u / u * (φ P.aevalIff_4 / P.aevalIff_4) ^ m := by
    rw [hfu, map_mul, map_zpow₀, div_zpow]
    have := inj φ _ hu0
    field_simp
  have hvb : P.val (φ u / u) = 1 := by
    rw [P.mvPolynomialIdentity_17 hC (Or.inr ((aevalEqU hC φ P h u).1.trans onePosFinrank).ge) hu0 onePosFinrank, (aevalEqU hC φ P h u).2]
    exact div_self ((P.valuationIdentityIff_2 hC hu0 (Or.inr onePosFinrank.ge)).2 onePosFinrank)
  have hzo : P.valuationIdentity ((φ P.aevalIff_4 / P.aevalIff_4) ^ m) = 0 := by rw [P.valuationIdentityIdentity hM hs0, ha, mul_zero]
  rw [hidImpl, P.algebraMapInProof_2 hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr hb.ge) (Or.inr hzo.ge), hvb, one_mul,
    P.valuationIdentity_22 hC hs0 ha]
  rfl

theorem univIdentity_2 (hC : CardInjectiveSupportMonomialPrimes) (arithmeticSubmoduleMatrix_87 : SupportMonomialCondition) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : PlaceImpl L K)
    (h : arithmeticActionImpl φ P = P) (q : K) (hq : q ≠ 0) :
    P.valuationIdentity (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = aevalIdentity_12 φ P ^ (P.valuationIdentity q + 2 * X.K P + 2) := by
  have hM := hC.unfoldVAdd
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
  obtain ⟨hDz, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
  have hu : P.valuationIdentity (φ P.aevalIff_4) = 1 := (aevalEqU hC φ P h _).1.trans hz
  have hu0 := inj φ _ hz0Impl
  obtain ⟨hValuationEqOne, hK'⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hu
  have hc := (arithmeticSubmoduleMatrix_87 L K K X X φ).1
  have hAevalIffIdentity_2 := (arithmeticSubmoduleMatrix_87 L K K X X φ).2.1 P.aevalIff_4
  have hInjIdentity := inj φ _ hDz
  obtain ⟨s, hs⟩ : ∃ s, s = X.D (φ P.aevalIff_4) / φ P.aevalIff_4 * P.aevalIff_4 / X.D P.aevalIff_4 := ⟨_, rfl⟩
  have ha0 : X.D (φ P.aevalIff_4) / φ P.aevalIff_4 ≠ 0 := div_ne_zero hValuationEqOne hu0
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha0 hz0Impl) hDz
  have heightOneSpectrum_6 : P.valuationIdentity s = 0 := by
    rw [hs, P.valuationIdentityIdentity_2 hM (mul_ne_zero ha0 hz0Impl) hDz, hM L K P _ _ ha0 hz0Impl, P.valuationIdentityIdentity_2 hM hValuationEqOne hu0, hz, hu]
    linarith [hK, hK']
  have hMetricIdentity := hC.ratFunc_27 L K X P (φ P.aevalIff_4) hu0
  rw [hu, Int.cast_one] at hMetricIdentity
  have hgeImpl : P.oneLeFinrank (-(X.K P) - 1) (X.D (φ P.aevalIff_4) / φ P.aevalIff_4) := by
    rw [P.valuationIdentityIff ha0, P.valuationIdentityIdentity_2 hM hValuationEqOne hu0, hu, hK']
    linarith
  have hrestrict := hC.ratFunc_18 L K X P P.aevalIff_4 _ hz hgeImpl
  have hvs : P.val s = 1 := by rw [hs, ← hrestrict, hMetricIdentity]
  have hw0 : (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hz0Impl hDz)
  have rEqZero : q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2 ≠ 0 := mul_ne_zero hq hw0
  obtain ⟨ho, hvImpl⟩ := cartanMatrixIdentity hC φ P h _ rEqZero
  have algebraMapAdjoinRoot : P.valuationIdentity (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) = P.valuationIdentity q + 2 * X.K P + 2 := by
    rw [hM L K P _ _ hq hw0, P.orderIdentity_3 hM (div_ne_zero hz0Impl hDz), P.valuationIdentityIdentity_2 hM hz0Impl hDz, hz, hK]
    push_cast; ring
  have hidImpl : pull X φ q / q =
      φ (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) / (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) * s ^ 2 := by
    rw [pullEqPow, hs, map_mul, map_pow, map_div₀, hAevalIffIdentity_2]
    field_simp
    try ring
  have hs2Impl : P.valuationIdentity (s ^ 2) = 0 := by rw [P.orderIdentity_3 hM hs0, heightOneSpectrum_6, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [hidImpl, hM L K P _ _ (div_ne_zero (inj φ _ rEqZero) rEqZero) (pow_ne_zero _ hs0), ho, hs2Impl, add_zero]
  · rw [hidImpl, P.algebraMapInProof_2 hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr ho.ge) (Or.inr hs2Impl.ge), hvImpl,
      P.valuationEqUnder hC (Or.inr heightOneSpectrum_6.ge), hvs, one_pow, mul_one, algebraMapAdjoinRoot]

theorem continuousLinearMapInProof (hC : CardInjectiveSupportMonomialPrimes) (φ ψ : K ≃ₐ[L] K) (P : PlaceImpl L K) (h : arithmeticActionImpl φ P = P) (h' : arithmeticActionImpl ψ P = P) :
    aevalIdentity_12 (φ * ψ) P = aevalIdentity_12 φ P * aevalIdentity_12 ψ P := by
  have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
  have hu0 := inj φ _ hz0Impl
  have ho := (cartanMatrixIdentity hC ψ P h' P.aevalIff_4 hz0Impl).1
  have hfaImpl := aevalEqU hC φ P h (ψ P.aevalIff_4 / P.aevalIff_4)
  have hidImpl : (φ * ψ) P.aevalIff_4 / P.aevalIff_4 = φ (ψ P.aevalIff_4 / P.aevalIff_4) * (φ P.aevalIff_4 / P.aevalIff_4) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
  have hb : P.valuationIdentity (φ P.aevalIff_4 / P.aevalIff_4) = 0 := (cartanMatrixIdentity hC φ P h _ hz0Impl).1
  unfold aevalIdentity_12
  rw [hidImpl, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr (hfaImpl.1.trans ho).ge) (Or.inr hb.ge),
    hfaImpl.2, mul_comm]

end MinimalPeriodDvdMinimalPeriodPosTheory

theorem pullIdentity_21 : DistConditionCondition_7 := by
  intro hC arithmeticSubmoduleMatrix_87 L K _ _ _ _ X
  exact ⟨fun P => ⟨MinimalPeriodDvdMinimalPeriodPosTheory.arithmeticActionEqEval P, MinimalPeriodDvdMinimalPeriodPosTheory.aevalIdentityEqOne_5 hC P⟩, MinimalPeriodDvdMinimalPeriodPosTheory.pullIdentity_16 X, fun φ ψ =>
    ⟨MinimalPeriodDvdMinimalPeriodPosTheory.arithmeticActionIdentity φ ψ, MinimalPeriodDvdMinimalPeriodPosTheory.pullIdentity_18 arithmeticSubmoduleMatrix_87 X φ ψ, fun n => ⟨MinimalPeriodDvdMinimalPeriodPosTheory.arithmeticActionIdentity_30 φ n, MinimalPeriodDvdMinimalPeriodPosTheory.pullIdentity_29 arithmeticSubmoduleMatrix_87 X φ n⟩,
      MinimalPeriodDvdMinimalPeriodPosTheory.bijectiveGtSmoothCurve φ, MinimalPeriodDvdMinimalPeriodPosTheory.algebraicIndependentEqZero hC φ, fun hφ P => MinimalPeriodDvdMinimalPeriodPosTheory.orderOfPos φ hφ P,
      fun P h => ⟨MinimalPeriodDvdMinimalPeriodPosTheory.cartanMatrixIdentity hC φ P h, MinimalPeriodDvdMinimalPeriodPosTheory.univIdentity_2 hC arithmeticSubmoduleMatrix_87 X φ P h, MinimalPeriodDvdMinimalPeriodPosTheory.continuousLinearMapInProof hC φ ψ P h⟩⟩⟩

end Arithmetic.FunctionFieldCurves.AutomorphismAge
