import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

namespace HKConjTheory

variable {L K K' : Type} [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K']

def conj (φ : K ≃ₐ[L] K') (D : Derivation L K' K') : Derivation L K K :=
  Derivation.mk' (φ.symm.toLinearMap ∘ₗ (D : K' →ₗ[L] K') ∘ₗ φ.toLinearMap) fun f g => by
    simp [Derivation.leibniz, smul_eq_mul]

theorem conjIdentity_3 (φ : K ≃ₐ[L] K') (D : Derivation L K' K') (f : K) :
    conj φ D f = φ.symm (D (φ f)) := rfl

theorem tendstoBound (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K')
    (f : K) : X'.D (φ f) = φ (X.D f) * X'.D (φ X.x) := by
  have h := DFunLike.congr_fun (hC.derivationCondition L K X.D (conj φ X'.D) X.x X.hD) f
  rw [Derivation.smul_apply, smul_eq_mul, conjIdentity_3, conjIdentity_3] at h
  have h2 := congrArg φ h
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

theorem evalIffFilter (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K') :
    X'.D (φ X.x) ≠ 0 := by
  intro h
  have := tendstoBound hC X X' φ (φ.symm X'.x)
  rw [AlgEquiv.apply_symm_apply, X'.hD, h, mul_zero] at this
  exact one_ne_zero this

theorem algebraicIndependentEqZero (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition L K] (φ : K ≃ₐ[L] K') (P : PlaceImpl L K) (f : K) :
    (P.injectiveIdentity_2 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).valuationIdentity (φ f) = P.valuationIdentity f ∧
    (P.injectiveIdentity_2 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).val (φ f) = P.val f :=
  hC.ratFunc_12 L K K' ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem surjectiveIffValuation (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition L K] [IrreducibleSubmoduleCondition L K'] (X : Frame L K) (X' : Frame L K')
    (φ : K ≃ₐ[L] K') (P : PlaceImpl L K) (P' : PlaceImpl L K')
    (htrImpl : ∀ f, P'.valuationIdentity (φ f) = P.valuationIdentity f ∧ P'.val (φ f) = P.val f) :
    (∀ q, q ≠ 0 → P'.valuationIdentity (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.valuationIdentity q + 2 * X.K P) ∧
    ∀ q, P.oneLeFinrank (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.aevalIff_4 / X'.D P'.aevalIff_4) ^ 2) =
        P.val (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) := by
  have hM := hC.unfoldVAdd
  have hc := evalIffFilter hC X X' φ
  have hinj : ∀ f : K, f ≠ 0 → φ f ≠ 0 := fun f hf h => hf (φ.injective (h.trans (map_zero φ).symm))
  have hz := P.evalIdentity_6 hC.ratFunc_3
  have hz0Impl := P.aevalIffNeZero hC.ratFunc_3
  obtain ⟨hDz, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
  have hu : P'.valuationIdentity (φ P.aevalIff_4) = 1 := (htrImpl _).1.trans hz
  obtain ⟨hValuationEqOne, hK'⟩ := X'.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P' hu
  have hAevalIffIdentity_2 := tendstoBound hC X X' φ P.aevalIff_4
  have hValuationIdentityIdentity_20 : P'.valuationIdentity (X'.D (φ P.aevalIff_4)) = P.valuationIdentity (X.D P.aevalIff_4) + P'.valuationIdentity (X'.D (φ X.x)) := by
    rw [hAevalIffIdentity_2, hM L K' P' _ _ (hinj _ hDz) hc, (htrImpl _).1]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hM L K' P' _ _ (hinj q hq) (pow_ne_zero 2 hc), P'.orderIdentity_3 hM hc, (htrImpl q).1, hK', hValuationIdentityIdentity_20, hK]
    push_cast; ring
  · by_cases hq0Impl : q = 0
    · subst hq0Impl
      simp only [map_zero, zero_mul]
      have := (htrImpl 0).2
      rwa [map_zero] at this
    have hz' := P'.evalIdentity_6 hC.ratFunc_3
    have hHzDistinct := P'.aevalIffNeZero hC.ratFunc_3
    obtain ⟨hMulIdentity_56, hAlgebraMapIdentity_48⟩ := X'.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P' hz'
    have hu0 : φ P.aevalIff_4 ≠ 0 := hinj _ hz0Impl
    have hInjIdentity : φ (X.D P.aevalIff_4) ≠ 0 := hinj _ hDz
    have ha0 : X'.D P'.aevalIff_4 / P'.aevalIff_4 ≠ 0 := div_ne_zero hMulIdentity_56 hHzDistinct
    obtain ⟨r, hr⟩ : ∃ r, r = X'.D P'.aevalIff_4 / P'.aevalIff_4 * φ P.aevalIff_4 / X'.D (φ P.aevalIff_4) := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (mul_ne_zero ha0 hu0) hValuationEqOne
    have aMemB : P'.valuationIdentity r = 0 := by
      rw [hr, P'.valuationIdentityIdentity_2 hM (mul_ne_zero ha0 hu0) hValuationEqOne, hM L K' P' _ _ ha0 hu0,
        P'.valuationIdentityIdentity_2 hM hMulIdentity_56 hHzDistinct, hz', hu]
      linarith [hK', hAlgebraMapIdentity_48]
    have hMetricIdentity := hC.ratFunc_27 L K' X' P' P'.aevalIff_4 hHzDistinct
    rw [hz', Int.cast_one] at hMetricIdentity
    have hgeImpl : P'.oneLeFinrank (-(X'.K P') - 1) (X'.D P'.aevalIff_4 / P'.aevalIff_4) := by
      rw [P'.valuationIdentityIff ha0, P'.valuationIdentityIdentity_2 hM hMulIdentity_56 hHzDistinct, hz', hAlgebraMapIdentity_48]
      linarith
    have hrestrict := hC.ratFunc_18 L K' X' P' (φ P.aevalIff_4) _ hu hgeImpl
    have hVrEqExp : P'.val r = 1 := by rw [hr, ← hrestrict, hMetricIdentity]
    have hidImpl : φ q * X'.D (φ X.x) ^ 2 * (P'.aevalIff_4 / X'.D P'.aevalIff_4) ^ 2 =
        φ (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) * (r⁻¹) ^ 2 := by
      rw [hr, map_mul, map_pow, map_div₀, hAevalIffIdentity_2]
      field_simp
    have hw : P.oneLeFinrank 0 (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2) := by
      have h1 : (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hz0Impl hDz)
      rw [P.valuationIdentityIff (mul_ne_zero hq0Impl h1), hM L K P _ _ hq0Impl h1, P.orderIdentity_3 hM (div_ne_zero hz0Impl hDz),
        P.valuationIdentityIdentity_2 hM hz0Impl hDz, hz]
      rw [P.valuationIdentityIff hq0Impl] at hq
      push_cast
      linarith [hK]
    have hw' : P'.oneLeFinrank 0 (φ (q * (P.aevalIff_4 / X.D P.aevalIff_4) ^ 2)) := by
      rcases hw with h | h
      · left; rw [h, map_zero]
      · right; rw [(htrImpl _).1]; exact h
    have hInrIdentity_50 : P'.oneLeFinrank 0 r⁻¹ := Or.inr (by rw [P'.orderIdentity hM hr0, aMemB]; simp)
    have hri : P'.oneLeFinrank 0 (r⁻¹ ^ 2) := by
      right; rw [P'.orderIdentity_3 hM (inv_ne_zero hr0), P'.orderIdentity hM hr0, aMemB]; simp
    rw [hidImpl, P'.algebraMapInProof_2 hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hw' hri, (htrImpl _).2,
      P'.valuationEqUnder hC hInrIdentity_50 2, P'.eqOrNeInvZeroEq hC hr0 aMemB, hVrEqExp]
    simp

end HKConjTheory

theorem tendstoBound_17 : DistConditionCondition_2 := by
  intro hC L K K' _ _ _ _ _ _ _ X X' φ
  exact ⟨HKConjTheory.evalIffFilter hC X X' φ, HKConjTheory.tendstoBound hC X X' φ, fun P P' hP =>
    HKConjTheory.surjectiveIffValuation hC X X' φ P P' (by subst hP; exact HKConjTheory.algebraicIndependentEqZero hC φ P)⟩

end Arithmetic.FunctionFieldCurves.AutomorphismAge
