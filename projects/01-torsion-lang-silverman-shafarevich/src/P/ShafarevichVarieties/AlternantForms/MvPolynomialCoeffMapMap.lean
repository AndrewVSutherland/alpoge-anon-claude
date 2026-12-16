import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.EvalEqCoeff

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem mvPolynomialCoeffMapMap : InrGtFlowData → IsDomainCharZeroCondition := by
  intro evalEqPow s N n d a b A E _ _ _ _ _ _ F mu
  obtain ⟨⟨e, -, he⟩, tb⟩ := evalEqPow.valueEqZero_11 s N d
  have evalEqSuccAbove : ∀ (L : Type) [Field L] (φ : A →+* L), valueEqZero_11 d (map φ F) = toAffinePoint φ (valueEqZero_11 d F) := fun L _ φ => funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [he, toAffinePoint, coeff_map, coeff_map, he]
  have ms := (evalEqPow.aevalInProof s N A F).2.2.2.2.2.1
  have dt : ∀ (L : Type) [Field L] (φ : A →+* L) I, (matrixInProof_85 I (map φ F)).det = φ (matrixInProof_85 I F).det := fun L _ φ I => by
    rw [(ms L φ).2.2.1, φ.map_det]
    rfl
  obtain ⟨u₁, n₁, h₁⟩ := MvPowerSeriesSliceCondition.evalEqCoeff_2 F (fun π : Equiv.Perm (Fin (s + 1)) => Prod.map π id) fun π => Equiv.Perm.sign π
  obtain ⟨lamSubmodule, n₂, h₂⟩ := MvPowerSeriesSliceCondition.uNeFinrank E (valueEqZero_11 d F)
  obtain ⟨u₃, n₃, h₃⟩ := evalEqPow.hMap_123 N n d a b A E _ (valueEqZero_11 d F) (tb A F mu).1
  refine ⟨u₁ * lamSubmodule * u₃, mul_ne_zero (mul_ne_zero n₁ n₂) n₃, fun L _ φ u0 h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at u0
  have r := h.rank
  have c := h.nice
  rw [evalEqSuccAbove] at r c
  refine ⟨h.pos, (map_ne_zero_iff _ (map_injective _ (IsFractionRing.injective A E))).2 fun z => h.ne (by rw [z, map_zero]),
    (ms E _).2.2.2.2 d mu, h₁ L φ u0.1.1 h.alt E _, ?_, ?_, h.trans.imp fun I hI => ?_⟩
  · rw [evalEqSuccAbove]
    exact (h₂ L φ u0.1.2).trans r
  · rw [evalEqSuccAbove]
    exact h₃ L φ u0.2 c
  · rw [dt] at hI ⊢
    exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 fun z => hI (by rw [z, map_zero])

end ProjectiveVarieties
