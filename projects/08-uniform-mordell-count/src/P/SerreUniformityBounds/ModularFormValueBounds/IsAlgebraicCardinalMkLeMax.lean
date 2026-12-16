module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Arithmetic.Variants.ModularFormHeights

open Cardinal

private theorem algebraMapIdentity_268 {R K M : Type} [Field R] [Field K] [Field M]
    [Algebra R K] [Algebra R M] [IsAlgClosed K] [IsAlgClosed M] {ι κ : Type} (v : ι → K)
    (w : κ → M) (e : ι ≃ κ) (hvImpl : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w) :
    ∃ τ : K ≃+* M, ∀ x : R, τ (algebraMap R K x) = algebraMap R M x := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hvImpl
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e₀ : Algebra.adjoin R (Set.range v) ≃ₐ[R] Algebra.adjoin R (Set.range w) :=
    hvImpl.1.aevalEquiv.symm.trans
      ((AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
        (by ext; simp) (by ext; simp)).trans hw.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K M e₀.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K M e₀.toRingEquiv (algebraMap R _ x)
  simpa using h

private theorem existsToAlgebraFaithfulSMul_2 {R K M : Type} [Field R] [Field K] [Field M] [IsAlgClosed K]
    [IsAlgClosed M] (f : R →+* K) (g : R →+* M) (hR : #R ≤ ℵ₀) (hK : ℵ₀ < #K) (hKM : #K = #M) :
    ∃ τ : K ≃+* M, ∀ x, τ (f x) = g x := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 f.injective
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).2 g.injective
  obtain ⟨ι, v, hvImpl⟩ := exists_isTranscendenceBasis' R K
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' R M
  have h₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' v hvImpl hR hK
  have h₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' w hw hR (hKM ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h₁.symm.trans (hKM.trans h₂))
  exact algebraMapIdentity_268 v w e hvImpl hw

public theorem isAlgebraicCardinalMkLeMax : IsAlgebraicCondition_3 := by
  intro L _ _ _ σ₁ σ₂
  have hL : #L ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ L).trans (by simp)
  have hC : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  exact existsToAlgebraFaithfulSMul_2 σ₁ σ₂ hL hC rfl

end Arithmetic.Variants.ModularFormHeights
