import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace SMulTranscendentalAlgebraMapIffTheory

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem finiteDimensionalIntermediateField_11 (x : F) [FiniteDimensional F E]
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    FiniteDimensional (IntermediateField.adjoin k {algebraMap F E x}) E := by
  set φ : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  set L := IntermediateField.adjoin k {x}
  set K := IntermediateField.adjoin k {algebraMap F E x}
  have hK : L.map φ = K := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hmem : ∀ a : L, φ a ∈ K := fun a => hK ▸ ⟨a, a.2, rfl⟩
  let _ : SMul L K := ⟨fun a b => ⟨φ a * b, K.mul_mem (hmem a) b.2⟩⟩
  have : IsScalarTower L K E := ⟨fun a b e => by
    rw [Algebra.smul_def (a • b), Algebra.smul_def b, Algebra.smul_def a,
      IsScalarTower.algebraMap_apply L F E, ← mul_assoc]
    rfl⟩
  have : Module.Finite L E := Module.Finite.trans F E
  exact Module.Finite.of_restrictScalars_finite L K E

end SMulTranscendentalAlgebraMapIffTheory

theorem algebraMapTranscendentalAlgebraMap : ArithmeticCondition_546 := by
  intro _ k F E _ _ _ _ _ _ _ _ hF
  obtain ⟨x, hx, hfin⟩ := hF.heightOneSpectrumEqAsIdeal
  exact
    { isAlgClosedInProof := hF.isAlgClosedInProof
      charZeroInProof := hF.charZeroInProof
      heightOneSpectrumEqAsIdeal := ⟨algebraMap F E x,
        (transcendental_algebraMap_iff (algebraMap F E).injective).mpr hx,
        SMulTranscendentalAlgebraMapIffTheory.finiteDimensionalIntermediateField_11 x⟩ }

end Arithmetic.FunctionFieldCurves
