import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace isAlgebraicField

open scoped IntermediateField.algebraAdjoinAdjoin

theorem coeffNeBinaryPolynomial {F K : Type} [Field F] [Field K] [Algebra F K] (t a : K)
    (ha : IsAlgebraic F⟮t⟯ a) :
    ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ MvPolynomial.aeval ![t, a] G = 0 := by
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![t, a] :=
    algebraicIndependent_iff.2 fun p hp => by
      by_contra hp0
      exact h p hp0 hp
  have htrImpl := hind.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  have h0 : (![t, a] '' {(0 : Fin 2)}) = {t} := by simp
  rw [h0] at htrImpl
  exact htrImpl (by simpa using ha.restrictScalars (Algebra.adjoin F {t}))

end isAlgebraicField

theorem isAlgebraicField : SchemeTowerConstantsCondition := by
  intro hS F _ _ C
  obtain ⟨t, ht, hfin⟩ := (hS.fieldInProof_4 F C).1
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨a, hTop⟩ := Field.exists_primitive_element F⟮t⟯ C.field
  obtain ⟨G, hG0Impl, hPolynomialEqZero_2⟩ := isAlgebraicField.coeffNeBinaryPolynomial (F := F) t a
    (Algebra.IsAlgebraic.isAlgebraic a)
  refine ⟨G.totalDegree, ![t, a], G, ?_, hG0Impl, hPolynomialEqZero_2, le_rfl⟩
  have hadj := adjoin_adjoin_left F {t} {a}
  rw [hTop, restrictScalars_top] at hadj
  have hr : Set.range ![t, a] = {t} ∪ {a} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_union, Set.mem_singleton_iff]
    constructor <;> rintro (h | h) <;> simp [h]
  rw [hr, ← hadj]

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
