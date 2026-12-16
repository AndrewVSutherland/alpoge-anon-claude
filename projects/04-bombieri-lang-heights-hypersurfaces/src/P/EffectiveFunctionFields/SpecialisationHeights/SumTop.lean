import P.BombieriLangHeights.DivisorialModels.AbcStatementPair

namespace Arithmetic.MilnorWood.Cone
open AbcStatement NumberField Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality Arithmetic.ExplicitHeights.LiftLangCondition

theorem sumTop : ArithmeticConditionCondition_79 := by
  intro G sum s n r X x h₀ hx top hτ hfam E _ _ z hz
  choose T hT using hτ
  have hT' : x ∘ T = X.τ := funext hT
  obtain ⟨hP, hD⟩ := submoduleInProof_4.topInProof_27 h₀ hx top hT' hfam
  have h := sum s (X.abcStatementPair x h₀ hx top) T hP hD E ⟨z.A, z.φ⟩ fun f hf => hz f (by simpa only [hT', atSum] using hf)
  simp only [submoduleInProof_4.topEqENNReal, hT', lamIdentity_9, distIdentity_53, placeLamIdentityEq, aevalEqC, arithmeticConeEq, atSum] at h
  exact h.imp id fun h ℓ hℓ hw => h ℓ hℓ fun w => (hw w).imp fun _ hu => ⟨hu.1.1, hu.1.2, hu.2⟩

end Arithmetic.MilnorWood.Cone
