module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.SizeCalculus

private theorem sumIdentity_39 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem aevalHMdet : MvPolynomialAevalCondition_36 := by
  intro ι F _ _ _ T ρ x hx hdetImpl
  set M := (matrixMvPolynomial_13 T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetImpl, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sumIdentity_39 T _ fun l hl => by simp [w, hl]]
    have hviImpl := congrFun hvImpl ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, matrixMvPolynomial_13, Matrix.of_apply,
      Pi.zero_apply] at hviImpl
    rw [← hviImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Impl (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
