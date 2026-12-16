import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.TangentVectorBounds.MvPolynomial

noncomputable section

namespace Arithmetic.TangentVectorBounds
namespace EtaleCoordinatesNumberFieldCondition

open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases

theorem sumIdentity_42 {K F σ : Type} [Field K] [Field F] [Fintype σ] (z : PointImpl K F) (a d : σ → K)
    (ha : ∀ i, a i ∈ z.A) (hd : ∀ i, d i ∈ z.A) : z.val (∑ i, a i * d i) = ∑ i, z.val (a i) * z.val (d i) := by
  have h := CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z (Sum.elim a d) (Sum.elim (fun i => z.val (a i)) fun i => z.val (d i))
    (fun i => by rcases i with i | i <;> exact ⟨by simp [ha, hd], by simp⟩)
    (∑ i, X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (σ ⊕ σ) ℤ)
  simpa using h.2

theorem algOfSizeGtAlgebraMap {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : AlgOfSize g y x) : AlgOfSize g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H = aeval (φ ∘ fun o : Option τ => o.elim x y) H :=
        congrArg (fun s => aeval s H) (funext fun o => by cases o <;> rfl)
    _ = 0 := by rw [← CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_7, hz, map_zero]

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  simp [Nat.one_le_two_pow]

end EtaleCoordinatesNumberFieldCondition
end Arithmetic.TangentVectorBounds
