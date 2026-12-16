module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

namespace Arithmetic.V.EffectiveForm.Field
open Matrix MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def matrixDependent (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) :
    Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma aevalIff_43 {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (matrixDependent T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, matrixDependent, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma aevalIff_63 {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) →
      (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (matrixDependent T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [not_exists, not_and]
  have key := aevalIff_43 T ρ x
  exact ⟨fun h v hvImpl hM => hvImpl (h v ((key v).1 hM).1 ((key v).1 hM).2),
    fun h v h₁ h₂ => by_contra fun hvImpl => h v hvImpl ((key v).2 ⟨h₁, h₂⟩)⟩

theorem aevalIff_11 : MvPolynomialSpecialisesCondition := by
  classical
  intro ι K F _ _ _ T ρ w x hwx hw hx
  refine ⟨hw, (aevalIff_63 T ρ w).2 fun h => ?_⟩
  exact (aevalIff_63 T ρ x).1 hx.2 (hwx _ h)

end Arithmetic.V.EffectiveForm.Field
