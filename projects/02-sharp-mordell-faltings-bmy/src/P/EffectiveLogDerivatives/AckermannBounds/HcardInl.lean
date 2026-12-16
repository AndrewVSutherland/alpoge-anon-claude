module
public import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory

namespace ArithmeticVariantsCondition_32

theorem aLePow_2 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β m G) : IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β n G :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

end ArithmeticVariantsCondition_32

theorem hcardInl : ArithmeticVariantsCondition_32 := by
  intro d e C e' C' he hC h n σ ν B _ _ _ _ _ _ β ρ hcard hρ F _ _ hd x v hx hdetImpl hvImpl shiftInProof_7
  rcases h n σ ν B β ρ hcard hρ F hd x v hx hdetImpl hvImpl shiftInProof_7 with ⟨H, hNeInProof, hs, hz⟩ | hle
  · exact Or.inl ⟨H, hNeInProof, ArithmeticVariantsCondition_32.aLePow_2 (he n) hs, hz⟩
  · refine Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl ?_)))
    exact_mod_cast hC n

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
