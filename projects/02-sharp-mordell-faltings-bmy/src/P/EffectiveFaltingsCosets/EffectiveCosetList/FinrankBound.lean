module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.HeightLeFinrank
public import P.EffectiveFaltingsCosets.EffectiveCosetList.FinrankBound2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

namespace LamCountableCondition

theorem pNeNatDegree_4 {F E : Type} [Field F] [Field E] [Algebra F E] (F₁ : IntermediateField F E) {κ : Type}
    (t : κ → F₁) {matrixGeneralLinearGroup_2 : ℕ} (x : E) (R : Polynomial (MvPolynomial κ ℤ)) (hRb : NatDegreeBoundedDegreeCondition matrixGeneralLinearGroup_2 R)
    (aevalCoeff_5 : ∃ k, aeval t (R.coeff k) ≠ 0) (hEvalGt : R.eval₂ (aeval fun q => (t q : E)).toRingHom x = 0) :
    ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ matrixGeneralLinearGroup_2 ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨k, hk⟩ := aevalCoeff_5
  refine ⟨R.map (aeval t).toRingHom, fun h0 => hk ?_, Polynomial.natDegree_map_le.trans hRb.1, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) h0
    simpa [Polynomial.coeff_map] using h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F₁ E).comp (aeval (R := ℤ) t).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show algebraMap F₁ E (aeval t p) = aeval (fun q => (t q : E)) p
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e1]
    exact hEvalGt

end LamCountableCondition

theorem finrankBound_67 {G : ℕ → ℕ} (nhdsInProof : LangImpl.NumberFieldPolynomialCondition G) {F E : Type} [Field F] [NumberField F] [Field E]
    [Algebra F E] (F₁ : IntermediateField F E) [NumberField F₁] {κ : Type} [Fintype κ] (t : κ → F₁) {r matrixGeneralLinearGroup_2 : ℕ}
    (e : Fin (r + 1) → E) (R : Fin (r + 1) → Polynomial (MvPolynomial κ ℤ)) (hRb : ∀ l, NatDegreeBoundedDegreeCondition matrixGeneralLinearGroup_2 (R l))
    (aevalCoeff_5 : ∀ l, ∃ k, aeval t ((R l).coeff k) ≠ 0)
    (hEvalGt : ∀ l, (R l).eval₂ (aeval fun q => (t q : E)).toRingHom (e l) = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y : Fin (r + 1) → F'), (∀ l, (y l : E) = e l) ∧
      finrank F F' ≤ finrank F F₁ * matrixGeneralLinearGroup_2 ^ (r + 1) ∧
      logHeight y ≤ finrank ℚ F' * ((r + 1) * (G matrixGeneralLinearGroup_2 * (1 + ∑ q, AbcStatement.ht (t q)))) := by
  classical
  obtain ⟨F', hF', hle, hmem, hdegImpl⟩ := finrankBound_53 F₁ e (fun _ => matrixGeneralLinearGroup_2) fun l =>
    LamCountableCondition.pNeNatDegree_4 F₁ t (e l) (R l) (hRb l) (aevalCoeff_5 l) (hEvalGt l)
  have := hF'
  let _ : Algebra F₁ F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let y : Fin (r + 1) → F' := fun l => ⟨e l, hmem l⟩
  let w : κ → F' := fun q => algebraMap F₁ F' (t q)
  have hw : ∀ c : MvPolynomial κ ℤ, aeval w c = algebraMap F₁ F' (aeval t c) := fun c =>
    aeval_algebraMap_apply _ _ _
  have hFinrankIdentity : ∀ l, AbcStatement.ht (y l) ≤ G matrixGeneralLinearGroup_2 * (1 + ∑ q, AbcStatement.ht (t q)) := by
    intro l
    have h := nhdsInProof matrixGeneralLinearGroup_2 F' κ w (y l) (R l) (hRb l) ?_ ?_
    · simpa only [w, GPointConditionCondition_2.algebraMapIdentity_10] using h
    · obtain ⟨k, hk⟩ := aevalCoeff_5 l
      exact ⟨k, by rw [hw]; exact (map_ne_zero _).2 hk⟩
    · apply (algebraMap F' E).injective
      rw [Polynomial.hom_eval₂, map_zero]
      have e1 : (algebraMap F' E).comp (aeval (R := ℤ) w).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' E (aeval w p) = aeval (fun q => (t q : E)) p
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e1]
      exact hEvalGt l
  refine ⟨F', hF', y, fun l => rfl, ?_, ?_⟩
  · simpa [Finset.prod_const] using hdegImpl
  · calc logHeight y ≤ finrank ℚ F' * ∑ l, AbcStatement.ht (y l) := GPointConditionCondition_2.heightLeFinrank_8 y
      _ ≤ finrank ℚ F' * ((r + 1) * (G matrixGeneralLinearGroup_2 * (1 + ∑ q, AbcStatement.ht (t q)))) := by
        gcongr
        calc ∑ l, AbcStatement.ht (y l) ≤ ∑ _l : Fin (r + 1), (G matrixGeneralLinearGroup_2 * (1 + ∑ q, AbcStatement.ht (t q)) : ℝ) :=
              Finset.sum_le_sum fun l _ => hFinrankIdentity l
          _ = _ := by simp

end Corollaries.LogCotangent.GCondition_2
