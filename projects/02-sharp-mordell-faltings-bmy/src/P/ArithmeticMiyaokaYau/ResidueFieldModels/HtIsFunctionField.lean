import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem htIsFunctionField : TowerConstantsCondition_3 := by
  intro evalEqPow E _ _ C m t t' hm ht ht'
  have hf : IsFunctionFieldImpl E C.field := (evalEqPow.uniformMordellCountSharpEqRoot E C).1
  have hsep := evalEqPow.mvPolynomialInProof_17 E C.field hf.1
  have hByIdentity_517 : ∀ u : C.field, Transcendental E u → CoeffSubfieldCondition E u := by
    intro u hu
    have : FiniteDimensional E⟮u⟯ C.field := hsep.1 u hu
    exact ⟨hu, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  obtain ⟨d, hd⟩ := (hsep.2.2 t' (hByIdentity_517 t' ht')).2 (D E C.field t)
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    have h01Impl := (hsep.2.2 t (hByIdentity_517 t ht)).1
    have : (1 : C.field) = 0 := h01Impl (by simp only [one_smul, zero_smul] at hd ⊢; exact hd.symm)
    exact one_ne_zero this
  have hpowImpl : power E m (D E C.field t) = d ^ m • power E m (D E C.field t') := by
    have h2 := ((evalEqPow.powers E C.field hf.1) t' m (hByIdentity_517 t' ht')).2 (fun _ => d)
    rw [← hd]
    simpa [power, Finset.prod_const] using h2
  refine ⟨d ^ m, pow_ne_zero _ hd0Impl, fun s => ⟨?_, fun σ => ?_⟩⟩
  · rw [hpowImpl, mul_smul]
  · rw [evalEqPow.fieldInProof_3 E C σ m s t]
    exact evalEqPow.fieldInProof_6 E C.field hf σ m t' t s d hm ht' hd.symm

end Arithmetic.Parshin.Scheme
