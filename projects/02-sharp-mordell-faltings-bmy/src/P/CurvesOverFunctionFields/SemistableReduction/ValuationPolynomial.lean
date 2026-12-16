import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

noncomputable def valuationPolynomial (hk : ValuationCoeffGenIdentityOffDiagData L b) : Valuation (Polynomial Ω) ℝ≥0 where
  toFun := genIdentity b
  map_zero' := (hk.zero 0).2 rfl
  map_one' := by rw [← C_1, hk.const, map_one]
  map_mul' := hk.mul
  map_add_le_max' := hk.add

theorem valuationPolynomialEqGenIdentity (hk : ValuationCoeffGenIdentityOffDiagData L b) (p : Polynomial Ω) : valuationPolynomial hk p = genIdentity b p := rfl

theorem nonZeroDivisorsLeValuation (hk : ValuationCoeffGenIdentityOffDiagData L b) :
    nonZeroDivisors (Polynomial Ω) ≤ (valuationPolynomial hk).supp.primeCompl := by
  intro p hp h
  exact nonZeroDivisors.ne_zero hp ((hk.zero p).1 h)

theorem ratFuncAlgEquivOfTranscendental : ValuationConditionCondition_18 := by
  intro hP L Ω F _ _ _ _ _ b hb z hz
  have hk := hP L Ω b hb
  let e := RatFunc.algEquivOfTranscendental (K := Ω) z hz
  let v := (valuationPolynomial hk).extendToLocalization (nonZeroDivisorsLeValuation hk) (RatFunc Ω)
  have key : ∀ p : Polynomial Ω, v (e.symm (aeval (AdjoinSimple.gen Ω z) p)) = genIdentity b p := fun p => by
    have : e.symm (aeval (AdjoinSimple.gen Ω z) p) = algebraMap (Polynomial Ω) (RatFunc Ω) p := by
      rw [AlgEquiv.symm_apply_eq, RatFunc.algEquivOfTranscendental_algebraMap]
    rw [this, Valuation.extendToLocalization_apply_map_apply, valuationPolynomialEqGenIdentity]
  refine ⟨v.comap (e.symm : Ω⟮z⟯ →+* RatFunc Ω), fun c => ⟨?_, ?_⟩⟩
  · have h1 : algebraMap Ω Ω⟮z⟯ c = aeval (AdjoinSimple.gen Ω z) (C c) := (aeval_C _ _).symm
    rw [Valuation.comap_apply, RingHom.coe_coe, h1, key, hk.const]
  · have h1 : AdjoinSimple.gen Ω z - algebraMap Ω Ω⟮z⟯ c =
        aeval (AdjoinSimple.gen Ω z) (X - C c) := by simp
    rw [Valuation.comap_apply, RingHom.coe_coe, h1, key, hk.lin]

end Arithmetic.FunctionFieldCurves.NodalReduction
